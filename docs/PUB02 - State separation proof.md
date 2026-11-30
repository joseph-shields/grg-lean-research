# PUB02 — state separation proof

**Result:** Theorem 4.3, “Schedule-dependent state separation”.

## Claim in plain language

Two different initial states can give identical readings at some acquisition
times. This theorem finds the smallest number of readings at which any two
distinct states differ. For each prime factor of the modulus, group the
acquisition times by their residue modulo the prime-field sampling rank. The
answer is the number of readings minus the size of the largest group across
all those primes. The proof constructs an actual nonzero state difference
that reaches this bound.

## Definitions and assumptions

| Symbol | Meaning |
| --- | --- |
| $q$ | Integer modulus with $q\ge2$ |
| $\kappa$ | Integer recurrence coefficient with $\kappa\ge1$ in the manuscript |
| $U$ | $\begin{pmatrix}0&1\\1&\kappa\end{pmatrix}$ over $R_q=\mathbb Z/q\mathbb Z$ |
| $\mathcal T$ | Nonempty schedule $t_0<\cdots<t_{m-1}$ of known nonnegative update counts |
| $e$ | First-coordinate row $(1,0)$ |
| $C_{\mathcal T}(x)$ | Complete labelled record $(eU^{t_i}x)_i$ |
| $z_\kappa(p)$ | First positive $n$ for which recurrence coefficient $A_n$ vanishes modulo $p$ |
| $N_{p,r}$ | Number of acquisition indices with $t_i\equiv r\pmod{z_\kappa(p)}$ |
| $d_{\mathcal T}$ | Minimum output weight among **distinct initial states** |

The Lean theorem accepts any finite nonempty type of labelled acquisitions,
including repeated times and an arbitrary label order. The manuscript's
strictly increasing schedule is a special case. This stronger domain keeps
the acquisition count $m$ and counts every output position separately.
Lean also accepts any natural $\kappa$; the stated positive-coefficient
case follows directly. The rank used here is the **projective row rank**
proved equal to the first zero index of $A_n$ in Lemma 4.1.

## Exact result

$$
d_{\mathcal T}
=m-\max_{p\mid q,\ p\text{ prime}}
\ \max_{0\le r<z_\kappa(p)}N_{p,r}(\mathcal T).
$$

The minimum ranges over differences of *distinct initial states*. If a
nonzero difference gives a zero record, the minimum is zero. Equal records
are therefore included; collapsing duplicate codewords would change the
meaning of the theorem.

## Step 1 — classify one prime-field zero pattern

Work over $\mathbb F_p$. At time $t$, the actual sampling row is $eU^t$.
It is nonzero because $U$ is invertible. A nonzero state difference $h$
has a one-dimensional annihilator: a row reads zero on $h$ exactly when
it points in the direction perpendicular to $h$.

Lemma 4.1 proves that two sampling rows have the same projective direction
exactly when their times agree modulo $z_\kappa(p)$. If one reading of $h$
vanishes at time $t_i$, then its zero readings occur **exactly** at the
labelled acquisitions in the class $t_i\bmod z_\kappa(p)$. If no reading
vanishes, its zero count is zero. Therefore no nonzero $h$ can have more
than $\max_r N_{p,r}$ zero readings, and every such output has weight at
least $m-\max_r N_{p,r}$.

This proof uses actual vectors and projective directions, so it does not
assume that the characteristic polynomial splits or has distinct roots.
In particular, a repeated-root prime such as $p=5$ when $\kappa=1$ is
included.

## Step 2 — attain the largest class over the prime field

A nonempty schedule has a largest class containing an actual acquisition
time $t$. Write $eU^t=(u,v)$ over $\mathbb F_p$ and choose

$$h_p=\binom{v}{-u}.$$

The row is nonzero, so $h_p$ is nonzero. Its reading at $t$ is
$uv-vu=0$. Step 1 then shows that its zero positions are **exactly**
that largest class. Its weight is $m-\max_rN_{p,r}$, which proves the
prime-field minimum rather than only a lower bound.

## Step 3 — transfer the exact minimum to the composite modulus

Lemma 4.2 applies to any finite-row, two-column matrix over $R_q$.
The formal schedule matrix has entry $(U^{t_i})_{0j}$, and its reduction
modulo a prime $p\mid q$ is precisely the schedule matrix over
$\mathbb F_p$. Thus the composite minimum equals the least prime-field
minimum. Substituting Step 2 and changing a minimum of $m-N$ into
$m$ minus the largest $N$ gives the displayed formula.

The Lean proof defines both nested maxima over the **actual prime factors**
and rank residues. It proves that a prime factor and a largest class exist.
There is no selection from an empty or unproved set.

## Step 4 — construct the composite attaining difference

Choose a prime $p\mid q$ and a class with the largest count across all
prime factors; choose any acquisition $t$ in that class. With
$eU^t=(u,v)$ modulo $p$, define

$$h=\frac{q}{p}\binom{v}{-u}\pmod q.$$

Here $q/p$ is an **integer quotient before reduction**. It does not use
division by $p$ inside $R_q$. Lemma 4.2 proves that this coordinate lift
is injective and that its complete matrix output has exactly the same
nonzero positions as the prime-field output. Consequently $h\ne0$ and
its record has weight $d_{\mathcal T}$. Every choice of prime and class
with the global largest count works.

Lean also proves that the schedule matrix output equals the first register
after the stated number of updates. It identifies the set of weights from
all pairs of distinct initial states with the set of weights from all
nonzero differences. Those links are needed to make the matrix minimum
the manuscript's complete-record distance.

## Worked example — three acquisitions modulo six

Take $q=6$, $\kappa=1$ and $\mathcal T=(0,1,3)$. Direct powers of $U$
give the actual schedule matrix

$$M=\begin{pmatrix}1&0\\0&1\\1&2\end{pmatrix}.$$

| Prime | Rank | Acquisition residues | Largest class |
| --- | ---: | --- | ---: |
| $2$ | $3$ | $0,1,0$ | $2$ |
| $3$ | $4$ | $0,1,3$ | $1$ |

The formula gives $d_{\mathcal T}=3-2=1$. The first row modulo two is
$(u,v)=(1,0)$. Its perpendicular is $(0,1)$ modulo two, and its lift by
$q/p=3$ is $(0,3)$ modulo six. Its actual record is $(0,3,0)$ and has
weight one. The earlier prime-support package proves the universal lower
bound by exhaustive finite-domain certificates; Lean proves that this
particular $M$ is the actual schedule matrix and that its state distance
and witness weight are both one. The general theorem is independent of
this finite example.

## Exact Lean correspondence

All declarations below are in `Continuance.ScheduledRecovery`.

| Component | Main declaration |
| --- | --- |
| Row reading, perpendicular nonzero vector and annihilator | `rowReading`, `perpendicular`, `perpendicular_nonzero`, `row_reading_perpendicular`, `row_reading_zero_iff_annihilator` |
| Projective direction and precise zero class | `scheduled_output_zero_iff_direction`, `scheduled_output_zero_iff_class`, `perpendicular_output_zero_iff_class` |
| Actual class counts and their attained maxima | `acquisitionBucket`, `largestAcquisitionBucket`, `exists_largest_acquisition_class`, `primeFactorBucket`, `largestPrimeAcquisitionBucket`, `exists_largest_prime_factor` |
| Lower bound and attaining prime-field state | `scheduled_support_lower_bound`, `perpendicular_attains_largest_class`, `exists_perpendicular_attaining_support`, `prime_schedule_minimum_support` |
| Actual schedule matrix and first-register update | `scheduledSamplingMatrix`, `scheduled_matrix_pair_output`, `scheduled_matrix_actual_reading` |
| Exact reduction of schedule matrix | `scheduled_matrix_reduction` |
| Composite minimum formula | `composite_schedule_minimum_support` |
| Distinct-state distance and boxed formula | `recordSeparationWeights`, `record_separation_weights_eq`, `scheduleStateDistance`, `schedule_state_distance_formula` |
| Explicit lifted perpendicular witness from any largest class | `primeClassWitness`, `prime_class_witness_attains`, `exists_prime_class_attaining_distance` |
| Exact small schedule example | `modulo6_schedule_example` |

Formal file: `Continuance/ScheduledRecovery/Separation.lean`.
Dependencies: `PrimeDirections.lean` (Lemma 4.1) and `PrimeSupport.lean`
(Lemma 4.2). A current build, complete transitive axiom audit and source
correspondence review are recorded in the verification receipt. Independent
mathematical review remains open.

[[PUB02 - Sampling directions proof|Prime-field directions]] · [[PUB02 - Prime support reduction proof|Prime support reduction]] · [[PUB02 - Proof Package|PUB02 index]]
