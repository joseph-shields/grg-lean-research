# PUB01 — first-valid-step proof

**Result:** Theorem 3, “First-valid-step criterion”. **Status:** Lean checked.

## Claim in plain language

Start with a state $r$ modulo $q$ and update it by multiplying by $\beta$. A polynomial comparison $P(T)=0$ might fail at $r$ and become true later. Define

$$M=\frac{q}{\gcd(q,P(\beta)r)}.$$

The comparison is true after $n$ steps exactly when $M$ divides $\beta^n$. Thus an onset exists exactly when every prime dividing $M$ also divides $\beta$. When it exists, its first step is

$$n_*=\max_{p\mid M}\left\lceil\frac{v_p(M)}{v_p(\beta)}\right\rceil.$$

If $M=1$, there are no primes in the maximum and $n_*=0$. Every later step also satisfies the comparison.

## Model and proof

The source assumes $q,\beta\ge2$. The Lean proof works for $q>0$ and $\beta>0$. States are canonical residues `ZMod q`; $P$ is an integer polynomial, so its evaluation may be negative. `sourceOnsetDivisor` uses the source's integer gcd of $q$ and $P(\beta)r$, with $r$ represented by `state.val`.

1. **Cancel the gcd.** For positive $q$, Lean proves $q\mid ab$ if and only if $q/\gcd(q,a)\mid b$. It writes $q=gq_1$ and $a=ga_1$ and uses $\gcd(q_1,a_1)=1$; no cancellation of a nonunit residue is assumed.
2. **Connect the trajectory.** The preceding polynomial theorem supplies $P(T)(T^nr)=P(\beta)\beta^nr$. A separate lemma checks that the gcd calculated with the canonical residue of $P(\beta)$ equals the gcd of the actual integer product $P(\beta)r$. This yields the exact source test $M\mid\beta^n$.
3. **Decide whether onset exists.** Mathlib's factorization theorem proves that some power of positive $\beta$ is divisible by positive $M$ exactly when the prime factors of $M$ are a subset of those of $\beta$. This is the paper's “every prime dividing $M$ divides $\beta$” condition.
4. **Find the first step.** `firstDividingExponent` takes the finite maximum of the natural ceiling divisions $v_p(M)\mathbin{\lceil/\rceil}v_p(\beta)$ over primes of $M$. Under the prime-support condition every denominator is positive. Lean proves $M\mid\beta^n$ if and only if that maximum is at most $n$, using the pointwise prime factorization divisibility criterion. This proves both validity at $n_*$ and failure at every earlier step.
5. **Persistence and empty case.** Divisibility of $\beta^n$ persists under multiplication by later powers. Lean transports this to the polynomial comparison and proves the empty maximum is zero when $M=1$.

## Exact Lean correspondence

| Source component | Checked declaration |
| --- | --- |
| Gcd cancellation | `divisibility_after_gcd` |
| The original integer gcd used in $M$ | `onset_source_gcd`; `sourceOnsetDivisor`; `source_onset_divisor_pos` |
| $P(T)(T^nr)=0\iff M\mid\beta^n$ | `polynomial_onset_source_divisibility` |
| Existence exactly under the prime-support condition | `onset_prime_support`; `polynomial_first_valid_step_exists` |
| Primewise ceiling maximum is the first valid step | `firstDividingExponent`; `first_dividing_exponent_criterion`; `polynomial_first_valid_step_threshold` |
| Empty maximum is zero | `first_dividing_exponent_one` |
| All later steps remain valid | `onset_persists`; `polynomial_onset_persists` |

**Code:** `Continuance/NumberOcean/Onset.lean`, using `Continuance/NumberOcean/PolynomialStateLaw.lean` for the polynomial action.

**Source:** supplied original review snapshot `PUB01/paper.tex`, Theorem 3 and proof, lines 162–179. The theorem is formalized in a stronger positive-modulus, positive-base domain. Independent mathematical review and the manuscript's later trajectory examples are separate supporting work.

[[PUB01 - Proof Package|PUB01 result map]] · [[00 - Proof Packages|All proof packages]]
