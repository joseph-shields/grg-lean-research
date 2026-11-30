# PUB02 — optimal schedule proof

**Result:** Theorem 5.1, “Optimal worst-case schedule”.

## Claim in plain language

For a fixed recurrence, first-coordinate sensor and number of acquisitions,
the schedule can move readings in time but cannot separate every pair of
initial states beyond a precise limit. The limiting prime factor is the one
whose sampling directions repeat fastest. Taking consecutive update times
achieves that limit.

## Definitions and assumptions

| Symbol | Meaning |
| --- | --- |
| $q$ | Fixed modulus, $q\ge2$ |
| $\kappa$ | Fixed recurrence coefficient, $\kappa\ge1$ in the paper |
| $m$ | Positive number of labelled acquisitions |
| $\mathcal T$ | Nonempty strictly increasing list of $m$ nonnegative update times |
| $z_\kappa(p)$ | Prime-field sampling rank for a prime $p\mid q$ |
| $z_{\min}$ | Least $z_\kappa(p)$ among actual prime factors of $q$ |
| $d_{\mathcal T}$ | Minimum output weight between distinct initial-state records |
| $\lceil m/z\rceil$ | Least integer $c$ such that $m\le zc$ |

The Lean upper bound applies to **any** finite nonempty labelled schedule,
including repeated times. Thus it covers the paper's distinct increasing
schedule. The constructed consecutive schedule is separately proved
strictly increasing and injective. Lean accepts any natural $\kappa$;
the paper's positive case is included. The first-coordinate sensor, update
rule and modulus stay fixed throughout the comparison.

## Exact result

$$d_{\mathcal T}\le m-\left\lceil\frac{m}{z_{\min}}\right\rceil.$$

For every starting time $s\ge0$, the schedule
$\mathcal T_s=(s,s+1,\ldots,s+m-1)$ satisfies equality.

## Step 1 — make the least rank an actual minimum

The modulus has a prime factor because $q\ge2$. For each such factor,
Lemma 4.1 provides an actual positive projective sampling rank.
Lean forms the set of these ranks, proves it is nonempty, and obtains a
prime factor **attaining** its least member. It proves $z_{\min}\ge2$.
This avoids applying a bound at an unspecified or nonexistent prime.

## Step 2 — prove the upper bound for every schedule

Take a prime factor whose rank is $z_{\min}$. The $m$ acquisition positions
fall into $z_{\min}$ rank-residue classes. The finite pigeonhole theorem
gives a class with at least $\lceil m/z_{\min}\rceil$ positions. Theorem
4.3 says the state distance is $m$ minus the largest class count over all
prime factors, so the distance cannot exceed the displayed limit.

Lean proves the ceiling threshold using its order definition:
$m\le z\lceil m/z\rceil$, while $z(\lceil m/z\rceil-1)<m$ for $m>0$.
It applies a finite fibre-count pigeonhole theorem to the **actual** map
$i\mapsto t_i\bmod z$ and identifies that fibre count with the paper's
acquisition bucket. No distribution assumption is made for an arbitrary
schedule.

## Step 3 — bound every class of a consecutive schedule

Fix any prime factor with rank $z$. In a block
$(s,s+1,\ldots,s+m-1)$, a single residue class contains at most
$\lceil m/z\rceil$ positions. The Lean proof maps each selected position
$i$ to its integer quotient $i/z$. All these quotients lie below
$\lceil m/z\rceil$. This map is injective **within one selected class**:
the class fixes the remainder of $s+i$ modulo $z$, hence fixes the
remainder of $i$; quotient and remainder together recover $i$.
The injection proves the cardinality bound for every residue, including
classes absent from the finite block.

Every prime rank $z$ is at least $z_{\min}$. A larger divisor cannot
increase the ceiling count, so all prime classes have size at most
$\lceil m/z_{\min}\rceil$. Step 2 supplies a class reaching that value.
Theorem 4.3 then gives equality for consecutive times. A proof of strict
increase confirms these times form an admitted paper schedule.

## Small example

With $q=6$, $\kappa=1$ and five acquisitions, the ranks are three at
$p=2$ and four at $p=3$, so $z_{\min}=3$. The bound is
$5-\lceil5/3\rceil=3$. At times $(0,1,2,3,4)$, the classes modulo rank
three have counts $(2,2,1)$; the classes modulo rank four have counts
$(2,1,1,1)$. The largest count is two, and Theorem 4.3 gives distance
three. This arithmetic illustrates the unrestricted Lean theorem; it is
not used to justify it.

## Exact Lean correspondence

All declarations below are in `Continuance.ScheduledRecovery`.

| Component | Declaration |
| --- | --- |
| Actual rank at a prime factor and its rank set | `primeFieldRank`, `primeSamplingRanks` |
| Least rank, attainment and lower bound two | `leastPrimeSamplingRank`, `exists_least_prime_sampling_rank`, `least_prime_sampling_rank_le`, `least_prime_sampling_rank_two_le` |
| Pigeonhole bound at a prime and across all primes | `prime_largest_bucket_ge_ceiling`, `global_bucket_ge_least_ceiling` |
| State-distance upper bound for every schedule | `schedule_distance_optimal_bound` |
| Consecutive times and their distinctness | `consecutiveTimes`, `consecutive_times_strictMono`, `consecutive_times_injective` |
| Class count via quotient/remainder injection | `consecutive_residue_bucket_le_ceiling`, `consecutive_largest_bucket_le_ceiling` |
| Every prime factor bounded by the least-rank ceiling | `consecutive_global_bucket_le_least_ceiling` |
| Attainment of the exact paper bound | `consecutive_schedule_optimal` |

Formal file: `Continuance/ScheduledRecovery/Optimal.lean`.
The prime-field direction and composite state-distance formula are proved
in the earlier packages. A current build, complete transitive axiom audit
and source correspondence review are recorded in the verification receipt.
Independent mathematical review remains open.

[[PUB02 - State separation proof|State separation theorem]] · [[PUB02 - Sampling directions proof|Sampling ranks]] · [[PUB02 - Proof Package|PUB02 index]]
