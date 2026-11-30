# PUB02 — sampling directions proof

**Result:** Lemma 4.1, “Sampling directions over a prime field”.

## Claim in plain language

Over a prime field, the direction of the sensor row repeats on a finite cycle.
Its first return gives an exact arithmetic clock: the recurrence term is zero
precisely at multiples of that cycle length. Two acquisition indices have the
same reading direction precisely when they occupy the same position in the cycle.

A reading direction forgets an overall nonzero scale. Its return does not
necessarily return the full state. This distinction is needed for the paper's
later record-separation formula.

## Definitions and assumptions

| Symbol | Meaning |
| --- | --- |
| $p$ | Prime; later applications choose a prime dividing the modulus $q$ |
| $K$ | The prime field $\mathbb F_p=\mathbb Z/p\mathbb Z$ |
| $\kappa$ | Fixed recurrence coefficient reduced into $K$ |
| $U$ | Matrix $\begin{pmatrix}0&1\\1&\kappa\end{pmatrix}$ |
| $e$ | First-coordinate sensor row $(1,0)$ |
| $r_t$ | Actual row $eU^t$, at nonnegative acquisition index $t$ |
| $A_n$ | Recurrence $A_0=0$, $A_1=1$, $A_{n+2}=\kappa A_{n+1}+A_n$ in $K$ |
| $[r_t]$ | Projective direction: nonzero scalar multiples represent the same direction |
| $z$ | Least positive index for which $A_z=0$ in $K$ |

The general proof works over any finite field. The prime-field instance gives
the manuscript's bound $p+1$. No quadratic root, diagonalisation or assumption
that a recurrence term eventually vanishes is added. Existence is proved.
The coefficient may be any field element, including zero after reduction.

## Step 1 — identify the actual sampling rows

Right multiplication of a row $(a,b)$ by $U$ gives

$$(a,b)U=(b,a+\kappa b).$$

Lean constructs this update as an invertible linear map, with inverse
$(a,b)\mapsto(b-\kappa a,a)$. Its iterates of $(1,0)$ are proved equal to the
first row of the actual matrix power $U^t$. Hence every $r_t$ is nonzero.

The second coordinate of $r_t$ is exactly $A_t$, including $t=0$.
For positive indices the row is $(A_{t-1},A_t)$.

## Step 2 — pass to directions

Two nonzero rows represent the same projective direction exactly when one
is a nonzero scalar multiple of the other. The linear update induces an
injective map of these directions. The actual direction $[r_t]$ is its
$t$-fold iterate of the initial direction $[e]$.

There are exactly $p+1$ directions over $\mathbb F_p$. One way to see the
count is to normalise each direction with nonzero second coordinate to
$(a,1)$, giving $p$ choices, and then add the direction $(1,0)$.
The formal proof uses mathlib's proved cardinality formula for the
projectivisation of a two-dimensional finite-field vector space.

## Step 3 — prove existence and the rank bound

An injective map on a finite set is a permutation. Its orbit starting at
$[e]$ therefore returns, and its least positive return is at most $p+1$.

A row returns to $[e]=[(1,0)]$ exactly when its second coordinate is zero.
Therefore a return at $t$ is equivalent to $A_t=0$. Lean proves that the
least projective return equals the manuscript's least positive zero index;
it proves both $A_z=0$ and minimality among positive zero indices.

At time one, $A_1=1\ne0$, so a return after one update is impossible. Thus

$$2\le z\le p+1.$$

The rank is not supplied as an assumption or inferred from a bounded search.

## Step 4 — locate every zero index

For a periodic orbit, return times are exactly multiples of its least
positive period. Translating the return criterion from Step 3 gives

$$A_n=0\text{ in }\mathbb F_p\quad\Longleftrightarrow\quad z\mid n.$$

This includes $n=0$, where both sides hold. It also proves that no positive
index below $z$ has a zero recurrence term.

The first-return matrix identity is checked explicitly:

$$U^z=A_{z-1}I,\qquad A_{z-1}\ne0.$$

Thus the return preserves every row direction, even if the scale differs
from one.

## Step 5 — compare any two acquisition indices

Reducing each acquisition index modulo $z$ preserves its projective direction.
Within the first $z$ positions, directions are distinct by minimality of the
cycle. Consequently

$$
[r_i]=[r_j]\quad\Longleftrightarrow\quad i\bmod z=j\bmod z.
$$

Lean converts this equality of projective classes back to the exact
proportional-row statement. Both forms are checked: existence of a field
scalar and existence of an explicitly nonzero field scalar. Nonzero rows
exclude scalar zero automatically.

## Worked example — direction return before state return

Take $p=3$ and $\kappa=1$. The first recurrence terms are

$$A_0,A_1,A_2,A_3,A_4=0,1,1,2,0\pmod3.$$

Lean checks the finite first-zero certificate and applies the general
minimality theorem to obtain $z=4$. The directions at indices $0,1,2,3$
are represented by $(1,0)$, $(0,1)$, $(1,1)$ and $(1,2)$ respectively.
At time four the row is $(2,0)$: the initial direction has returned, but
the row has changed scale.

The actual matrix satisfies

$$U^4=2I\ne I,\qquad U^8=I.$$

These matrix identities are checked with ordinary Lean decision procedures.
The general all-index and all-field statements use mathematical proofs.
No full-state period of four is claimed.

## Exact Lean correspondence

All declarations below are in `Continuance.ScheduledRecovery`.

| Component | Declaration |
| --- | --- |
| Invertible linear row update | `rowUpdate`, `row_update_iterate_zero` |
| Actual nonzero matrix rows | `samplingRow`, `sampling_row_nonzero`, `sampling_row_matrix_power` |
| Row's second coordinate is $A_t$ | `sampling_row_second` |
| Actual projective directions and update | `samplingDirection`, `directionUpdate`, `direction_update_injective` |
| Projective orbit of the initial sensor | `sampling_direction_next`, `sampling_direction_iterate` |
| Return iff recurrence term is zero | `sampling_direction_return_iff` |
| Exact projective cardinality | `sampling_direction_card` |
| Rank existence, lower and upper bounds | `samplingRank`, `sampling_rank_positive`, `sampling_rank_lower_bound`, `sampling_rank_upper_bound`, `prime_sampling_rank_bounds` |
| Rank is the least positive zero index | `sampling_rank_first_zero`, `sampling_rank_eq_of_first_zero` |
| All zero indices are rank multiples | `coefficient_zero_iff_rank_dvd` |
| First-return scalar matrix and nonzero scale | `update_matrix_at_sampling_rank`, `sampling_rank_return_scalar_nonzero` |
| All-index equality and proportionality | `sampling_direction_eq_iff_mod`, `sampling_rows_proportional_iff_mod`, `sampling_rows_nonzero_proportional_iff_mod` |
| Modulo three certificate and distinct returns | `modulo3_sampling_rank`, `modulo3_projective_return_not_state_return` |

Formal file: `Continuance/ScheduledRecovery/PrimeDirections.lean`.
Acceptance requires a current build, complete transitive axiom audit and reviewed
manuscript correspondence. Independent mathematical review remains open.
The prime-support reduction and separation formula still require their own proofs.

[[PUB02 - Recurrence and sampling proof|Recurrence identities]] · [[PUB02 - Sensor recovery proof|Sensor criterion]] · [[PUB02 - Proof Package|PUB02 index]]
