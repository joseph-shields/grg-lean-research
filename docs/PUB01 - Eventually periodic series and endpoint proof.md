# PUB01 — eventually periodic series and endpoint

**Source:** frozen `paper.tex`, lines 444–453. **Status:** the finite-state eventual-cycle claim, the printed formal generating-function structure, its value at $z=1/\beta$, the pure-cycle word fraction and the maximal-word endpoint are Lean checked with their stated scopes.

## Why a trajectory eventually repeats

The canonical remainder after one digit is a deterministic function on the finite set of states modulo $q$. Some two iterates must agree. Once they do, every later pair of states agrees at the same separation. `finite_orbit_eventually_periodic` proves this for any function on a finite type; `canonical_remainder_eventually_periodic` and `canonical_digits_eventually_periodic` apply it to the actual remainder and emitted-digit maps. A transient of length $t$ is followed by a cycle of positive length $L$.

## The formal series

Write the transient digits as $a_1,\ldots,a_t$ and one repeating block as $e_1,\ldots,e_L$. Their finite polynomials are $A(z)=\sum_{j=1}^{t}a_jz^j$ and $E(z)=\sum_{j=1}^{L}e_jz^j$. `repeatedBlockPrefix` adds any finite number $N$ of correctly shifted copies of $E$. Lean proves the geometric identity

$$(1-z^L)(G_N(z)-A(z))=z^tE(z)(1-z^{LN}).$$

In the formal power-series ring, $1-z^L$ is invertible because its constant coefficient is 1. `eventualFormalSeries` constructs

$$G(z)=A(z)+z^t\frac{E(z)}{1-z^L},$$

and `eventual_formal_series_identity` and `eventual_formal_series_unique` check its defining equation and uniqueness. The finite-prefix identity explains the repeated coefficients without an analytic convergence assumption. These are formal identities; numerical substitution is a separate claim.

## Substituting the reciprocal base

For an actual starting remainder, `trajectory_digit_word_eq_quotient` proves that the positional sum of any finite digit prefix is its actual quotient word. `trajectory_digit_sum_at_inverse_base` then proves

$$\sum_{j=1}^{t}a_j\beta^{-j}=\frac{W_t}{\beta^t},$$

and the same result holds for the cycle block. The two quotient/remainder balances and the tail's period closure yield the exact rational fraction

$$\frac{r_0}{q}=\frac{W_t}{\beta^t}+\frac{W_L}{\beta^t(\beta^L-1)}.$$

`canonical_eventual_word_fraction` proves the existence of such $t,L$ for every canonical input; `canonical_series_at_inverse_base` proves the displayed generating expression evaluated at $z=1/\beta$ equals $r_0/q$, using the actual digit sums. For a purely periodic stream the transient term vanishes and `periodic_word_fraction` gives the source's $0.\overline W_\beta=W/(\beta^k-1)$.

## The all-maximal word

For a canonical fractional stream that closes after $k$ digits, $r<q$ and the balance is $qW=(\beta^k-1)r$. Thus `periodic_word_not_maximal` proves $0\le W<\beta^k-1$. `maximal_word_fraction_is_one` separately checks that the formal all-maximal block $W=\beta^k-1$ has repeating value exactly 1. It is the alternative endpoint expansion, outside the canonical fractional remainder cycle. The requirement $k>0$ and $\beta>1$ keeps the denominator nonzero.

| Printed clause | Lean evidence |
| --- | --- |
| Finite remainders lead to transient and cycle | `canonical_remainder_eventually_periodic`, `canonical_digits_eventually_periodic` |
| Geometric repetition and formal generating function | `repeated_block_geometric`, `eventual_formal_series_identity`, `eventual_formal_series_unique` |
| Reciprocal-base evaluation equals the input fraction | `trajectory_digit_sum_at_inverse_base`, `canonical_series_at_inverse_base` |
| Purely periodic word fraction | `periodic_word_fraction` |
| Canonical strict word bound and endpoint 1 | `periodic_word_not_maximal`, `maximal_word_fraction_is_one` |

**Code:** `Continuance/NumberOcean/EventuallyPeriodicSeries.lean`, with the circular inverse in `PeriodicDigitInverse.lean`. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Periodic digit inverse and decimation proof|Complete-cycle inverse]] · [[PUB01 - Proof Package|PUB01 result map]]
