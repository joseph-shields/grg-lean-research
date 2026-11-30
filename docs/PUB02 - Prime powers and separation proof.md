# PUB02 — prime powers and separation proof

**Result:** Corollary 4.4, “Prime powers affect counts, not the weakest separation”.

## Claim in plain language

For a fixed recurrence and acquisition schedule, the weakest separation
between records depends on *which* primes divide the modulus. Increasing
the exponent of a prime factor leaves that minimum separation unchanged.
The number of initial states compatible with a record can still change.

## Exact assumptions and result

Let $q\ge2$, let $\kappa\ge1$, and use the paper's nonempty increasing
schedule $\mathcal T$. Define

$$\operatorname{rad}(q)=\prod_{p\mid q,\ p\text{ prime}}p.$$

Then

$$d_{\mathcal T}(q)=d_{\mathcal T}(\operatorname{rad}(q)).$$

The Lean distance proof works for any natural $\kappa$ and any finite
nonempty labelled schedule, including repeated times. These cases include
the paper's assumptions. It retains the full state space over each modulus;
the distance is zero when two distinct states have identical records.

## Step 1 — compare the prime factors

The product defining $\operatorname{rad}(q)$ is at least two because a
modulus $q\ge2$ has a prime factor. Mathlib's exact prime-factor theorem
shows

$$\{p:p\mid\operatorname{rad}(q),\ p\text{ prime}\}
=\{p:p\mid q,\ p\text{ prime}\}.$$

Lean proves a separate statement that any two moduli with the same prime
factor set have the same largest acquisition-class count. The class count
for a chosen prime depends on $p$, $\kappa$ and the schedule; it does not
depend on the exponent of $p$ in the original modulus.

## Step 2 — apply the separation theorem

Theorem 4.3 expresses each distance as the number of acquisitions minus
the largest class count over its prime factors. Both moduli have the same
number of acquisitions and, by Step 1, the same largest count. Their
distances are equal. This is an unrestricted equality for every admitted
modulus and schedule, rather than a conclusion drawn from finite examples.

## Step 3 — show that fibre sizes can differ

Take $\kappa=1$ and times $(0,25)$. The exact recurrence term is
$A_{25}=75025$, divisible by $25$. The established one-lag fibre theorem
gives

$$|C_{\mathcal T}^{-1}(C_{\mathcal T}(x))|
=\gcd(q,A_{25}).$$

| Modulus | Separation | States in every attained fibre |
| --- | ---: | ---: |
| $5$ | $0$ | $5$ |
| $25$ | $0$ | $25$ |

Lean checks $A_{25}=75025$, applies the general fibre theorem at both
moduli, and proves the two finite gcd values. It also constructs a
nonzero invisible state difference at times $(0,25)$ modulo five and uses
the radical-distance theorem to prove zero separation modulo twenty-five.
Thus the table's distance and count columns have separate exact proofs.

## Exact Lean correspondence

All declarations below are in `Continuance.ScheduledRecovery`.

| Component | Declaration |
| --- | --- |
| Distinct-prime product and its admissibility | `radicalModulus`, `radical_modulus_admitted` |
| Same prime factors and same largest acquisition class | `radical_modulus_prime_factors`, `largest_prime_bucket_of_same_factors` |
| General radical invariance | `schedule_distance_radical` |
| Exact recurrence value and fibre counts | `coefficient_twenty_five`, `modulus_five_twentyfive_fibres` |
| Both zero-distance examples | `modulus_five_twentyfive_zero_distance` |

Formal file: `Continuance/ScheduledRecovery/Radical.lean`.
Dependencies: the verified separation formula in `Separation.lean` and
the verified one-lag fibre formula in `LagReduction.lean`. A current build,
complete transitive axiom audit and source correspondence review are
recorded in the verification receipt. Independent mathematical review
remains open.

[[PUB02 - State separation proof|Separation theorem]] · [[PUB02 - Lag reduction proof|One-lag fibre count]] · [[PUB02 - Proof Package|PUB02 index]]
