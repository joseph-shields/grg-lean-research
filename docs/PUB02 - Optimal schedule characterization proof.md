# PUB02 — optimal schedule characterization proof

**Result:** Corollary 5.2, “Characterization of all optimal schedules”.

## Claim in plain language

Consecutive times are one way to reach the best possible separation.
This corollary describes **every** schedule that reaches it: no prime-factor
sampling class may contain more than the unavoidable ceiling number of
readings. The condition tests all actual prime factors and all of their
rank-residue classes.

## Definitions and assumptions

Fix $q\ge2$, $\kappa\ge1$, the first-coordinate sensor and a nonempty
strictly increasing schedule $\mathcal T$ with $m$ readings. For each
prime $p\mid q$, let $z_\kappa(p)$ be its sampling rank, let
$N_{p,r}(\mathcal T)$ count times in rank residue $r$, and put
$z_{\min}=\min_{p\mid q}z_\kappa(p)$.

Lean proves the criterion for any finite nonempty labelled schedule,
including repeated times; the paper's schedules are included. It uses
the actual distinct-initial-state distance, which is zero if distinct
states have the same full record. The update, modulus and sensor remain
fixed throughout.

## Exact statement

The schedule reaches the Theorem 5.1 optimum exactly when

$$
d_{\mathcal T}=m-\left\lceil\frac{m}{z_{\min}}\right\rceil
\quad\Longleftrightarrow\quad
N_{p,r}(\mathcal T)\le\left\lceil\frac{m}{z_{\min}}\right\rceil
\quad\text{for every }p\mid q\text{ and every }0\le r<z_\kappa(p).
$$

There is no requirement that the schedule be consecutive. Any pattern
meeting all these class bounds is optimal.

## Step 1 — reduce every class bound to one largest count

Lean defines the actual count in a selected prime and rank-residue class.
Taking the maximum across all residues and all prime factors gives exactly
the largest acquisition count in Theorem 4.3. A finite maximum is at most
the ceiling if and only if **each** entry is at most the ceiling. The proof
checks both implications, including classes with no acquisition.

## Step 2 — connect the count to distance

Theorem 4.3 says $d_{\mathcal T}=m-L$, where $L$ is the largest prime class.
Theorem 5.1's pigeonhole step proves
$L\ge\lceil m/z_{\min}\rceil$ for every schedule. Both $L$ and the
ceiling are at most $m$. Therefore

$$m-L=m-\lceil m/z_{\min}\rceil
\quad\Longleftrightarrow\quad
L\le\lceil m/z_{\min}\rceil.$$

The lower bound turns that last inequality into equality. Step 1 replaces
it with the statement about **every** prime and class, proving the full
if-and-only-if criterion. The bounds by $m$ matter because natural-number
subtraction is truncated; Lean proves them before cancelling anything.

## Example of a nonconsecutive optimum

For $q=6$, $\kappa=1$ and $m=3$, the prime ranks are three and four, so
$\lceil m/z_{\min}\rceil=1$. Times $(0,1,2)$ are consecutive and have
one reading per class at both primes. Times $(0,2,7)$ are nonconsecutive:
their residues are $(0,2,1)$ modulo rank three and $(0,2,3)$ modulo rank
four. Every class still contains at most one reading, so this schedule
also attains the optimum. Times $(0,1,5)$ fail because their residues
modulo rank four are $(0,1,1)$, with two readings in one class.

The unrestricted theorem is formally proved; the small arithmetic is an
illustration of how to inspect a candidate schedule.

## Exact Lean correspondence

All declarations below are in `Continuance.ScheduledRecovery`.

| Component | Declaration |
| --- | --- |
| Actual count for one prime and one residue | `primeClassCount` |
| Every class bound iff global largest-class bound | `all_prime_classes_le_iff_global_le` |
| Full optimal-distance iff all-class-count criterion | `optimal_schedule_iff_all_prime_classes_bounded` |

Formal file: `Continuance/ScheduledRecovery/OptimalCharacterization.lean`.
The actual distance formula and unavoidable pigeonhole bound are in
`Separation.lean` and `Optimal.lean`. A current build, full transitive
axiom audit and source correspondence review are recorded in the
verification receipt. Independent mathematical review remains open.

[[PUB02 - Optimal schedule proof|Optimal bound and attainment]] · [[PUB02 - State separation proof|State separation]] · [[PUB02 - Proof Package|PUB02 index]]
