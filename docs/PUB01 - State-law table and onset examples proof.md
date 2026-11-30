# PUB01 — state-law counts and exact onset examples

**Source:** unnumbered table and examples after Theorems 2 and 3, `PUB01/paper.tex`, lines 142–156 and 177–195. **Status:** all four table rows, their stated meanings, the modulo-89 identity, and the modulo-178/267 onset contrast are Lean checked.

## What the table counts

For a state update $T(r)=\beta r\pmod q$, applying an integer polynomial $P$ to the update is the same as multiplying the state by $P(\beta)$. Theorem 2 already proves this for the actual polynomial action. The supporting module counts the **canonical states satisfying that action**, rather than treating the displayed gcd as a detached formula:

| Comparison polynomial | State condition | Number of states |
| --- | --- | --- |
| $x^n$ | $T^n(r)=0$ | $\gcd(q,\beta^n)$ |
| $x^n-1$ | $T^n(r)=r$ | $\gcd(q,\beta^n-1)$ |
| $x^n+1$ | $T^n(r)=-r$ | $\gcd(q,\beta^n+1)$ |
| Any integer $P$ | $P(T)(r)=0$ | $\gcd(q,P(\beta))$ |

For $n>0$, the return row counts every state whose **least period divides $n$**; it does not count only states whose least period equals $n$. Lean connects return after $n$ steps with divisibility by Mathlib’s least-period theorem. Zero satisfies every polynomial comparison, so every row includes it. The mirror row can include a self-mirror state: zero is one.

## One law on every state modulo 89

The displayed integer identity is exact:

$$x^2-x-1=(x-10)(x+9)+89.$$

At $x=10$, the residual is 89. It vanishes modulo 89, so the polynomial comparison holds on **every** state. Lean also checks the direct operator form $T^2(r)=T(r)+r$ for every $r\in\mathbb Z/89\mathbb Z$. This statement begins at index zero. The always-available degree-one law $T-\beta I=0$ is checked separately.

## The same law starts later modulo 178

For $q=178$, $\beta=10$, $P(x)=x^2-x-1$, and initial state $r_0=1$, the residual 89 does not vanish modulo 178. The onset divisor is

$$M=\frac{178}{\gcd(178,89)}=2.$$

Thus $P(T)(T^n r_0)=0$ exactly when $n\ge1$. Lean checks this through Theorem 3’s exact least-step criterion. It also proves that **every** canonical modulo-178 state has an even successor, and that every resulting trajectory satisfies $r_{n+2}=r_{n+1}+r_n$ modulo 178 for all $n\ge1$. The figure’s displayed path, $1\to10\to100\to110\to32\to142\to174$, is checked term by term.

## Why the modulo-267 law never starts

With the same base, polynomial and initial state, $267=3\cdot89$ gives

$$M=\frac{267}{\gcd(267,89)}=3.$$

The prime 3 does not divide the base 10. Theorem 3 therefore rules out **every finite onset step** on this orbit. Lean proves the universal statement over all natural step counts; a short numerical trajectory would be weaker.

## Exact Lean correspondence

| Source clause | Checked declaration |
| --- | --- |
| General and three specific zero-state counts | `polynomial_zero_count_eq_gcd`; `zero_after_steps_count`; `return_after_steps_count`; `mirror_after_steps_count` |
| Printed meanings, least period and zero inclusion | `zero_row_iff_iterate_zero`; `return_row_iff_iterate_eq`; `mirror_row_iff_iterate_neg`; `return_period_divides_steps`; `zero_satisfies_every_state_law` |
| Modulo-89 polynomial identity, recurrence and degree-one law | `fibonacci_comparison_identity`; `fibonacci_comparison_eval`; `modulo89_fibonacci_law`; `modulo89_fibonacci_recurrence`; `linear_state_law_zero` |
| Modulo-178 failure, divisor, first step, path and later recurrence | `modulo178_initial_comparison_fails`; `modulo178_onset_divisor`; `modulo178_first_valid_step`; `modulo178_successors_even`; `modulo178_residual_divides_later`; `modulo178_displayed_path`; `modulo178_recurrence_after_first` |
| Modulo-267 divisor and absence of any onset | `modulo267_onset_divisor`; `modulo267_no_valid_step` |

**Code:** `Continuance/NumberOcean/StateLawTableExamples.lean`. The general source theorems remain in `PolynomialStateLaw.lean` and `Onset.lean`. No primality assumption is added. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Polynomial state-law proof|Theorem 2]] · [[PUB01 - First-valid-step proof|Theorem 3]] · [[PUB01 - Proof Package|PUB01 result map]]
