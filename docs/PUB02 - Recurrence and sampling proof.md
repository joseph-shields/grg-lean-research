# PUB02 — recurrence and sampling proof

**Result:** Lemma 2.1, “Recurrence and sampling identities”.

**Scope:** the manuscript has integer $\kappa\ge1$ and modulus $q\ge2$.
The matrix identities hold in any commutative ring. The gcd proof holds for
all nonnegative integer coefficients, so it includes every admitted $\kappa$.

## Claim in plain language

The same recurrence coefficients describe every repeated update and every
pair of sampling directions. The greatest common divisor of two recurrence
terms is determined by the greatest common divisor of their indices.

## Definitions

| Symbol | Meaning |
| --- | --- |
| $U$ | Update matrix $\begin{pmatrix}0&1\\1&\kappa\end{pmatrix}$ |
| $A_n$ | Integer sequence with $A_0=0$, $A_1=1$, $A_{n+2}=\kappa A_{n+1}+A_n$ |
| $I$ | Identity matrix |
| $e$ | Sensor row $(1,0)$; $eU^n$ is the first row of $U^n$ |
| $i,j$ | Acquisition indices, with $0\le i<j$ |
| $\gcd$ | Nonnegative greatest common divisor |

An acquisition index counts updates. It does not assign a physical duration
to an update.

## Step 1 — calculate the matrix powers

Induction gives, for $n\ge1$,

$$U^n=\begin{pmatrix}A_{n-1}&A_n\\A_n&A_{n+1}\end{pmatrix}
=A_nU+A_{n-1}I.$$

The base case is $U^1=U$. Multiplying the displayed matrix by $U$ advances
both rows by the defining recurrence, giving the induction step.

Lean writes the positive exponent as $m+1$ and proves both equalities as
matrix equalities. The statement is stronger than equality at a selected state.

## Step 2 — factor the two sampling rows

Let $h=j-i>0$. Both rows share the initial power:

$$\begin{pmatrix}eU^i\\eU^j\end{pmatrix}
=\begin{pmatrix}e\\eU^h\end{pmatrix}U^i.$$

The first matrix on the right has determinant $A_h$.
Since $\det U=-1$, determinant multiplication gives

$$\det\begin{pmatrix}eU^i\\eU^j\end{pmatrix}=(-1)^iA_{j-i}.$$

The proof includes $i=0$ and every positive lag, with the actual matrix
determinant checked in Lean.

For two readings, multiplication by $(-1)^i$ does not affect whether the
determinant is a unit. A residue $A_{j-i}$ is a unit modulo $q$ exactly when
$\gcd(q,A_{j-i})=1$. The scheduled two-reading record is injective under
exactly that gcd condition, so its determinant is a unit exactly when the
two readings recover the initial state. This holds with any first acquisition
time and for composite moduli. Lean's direct bridge is
`two_reading_determinant_unit_iff_gcd` together with
`two_reading_recovery_iff_determinant_unit` in `LagReduction.lean`.

## Step 3 — prove adjacent terms are coprime

The recurrence permits one Euclidean reduction:

$$\gcd(A_{n+1},A_{n+2})
=\gcd(A_{n+1},\kappa A_{n+1}+A_n)
=\gcd(A_{n+1},A_n).$$

Repeating reaches $\gcd(A_0,A_1)=\gcd(0,1)=1$.
Thus every adjacent pair is coprime.

## Step 4 — reduce gcds by their indices

Induction also establishes the addition identity

$$A_{m+n+1}=A_mA_n+A_{m+1}A_{n+1}.$$

For $n>0$, reindexing gives

$$A_{m+n}=A_{n-1}A_m+A_nA_{m+1}.$$

Taking the gcd with $A_m$ removes the first term. Since $A_{m+1}$ is
coprime to $A_m$, its factor can then be removed. This proves

$$\gcd(A_m,A_{n+m})=\gcd(A_m,A_n).$$

It also holds for $n=0$. Repeating the reduction removes any multiple of $m$
from the second index. The Euclidean algorithm on the indices therefore proves

$$\gcd(A_m,A_n)=A_{\gcd(m,n)}.$$

When one index is zero, this is $\gcd(0,A_n)=A_n$.
When both are zero, both sides are zero. These cases are included in the proof.

## Step 5 — connect the number domains

Lean first proves the gcd identity for natural-number terms.
A ring homomorphism preserves every recurrence term, so casting the natural
sequence into $\mathbb Z$ gives exactly the manuscript's integer sequence.
A nonnegative integer coefficient equals the cast of its natural value.
The integer-gcd version is also proved explicitly, with the nonnegative gcd
cast back into $\mathbb Z$.

## Exact Lean correspondence

All names below belong to `Continuance.ScheduledRecovery`.

| Claim or proof step | Checked declaration |
| --- | --- |
| Matrix entries after any positive power | `update_matrix_power` |
| Matrix operator-power identity | `update_matrix_operator_power` |
| Actual sampling-row factorisation | `sampling_rows_factor` |
| Initial-lag determinant | `initial_sampling_determinant` |
| Arbitrary increasing-index determinant | `sampling_determinant` |
| Two-reading determinant unit and exact recovery | `two_reading_determinant_unit_iff_gcd`, `two_reading_recovery_iff_determinant_unit` |
| Addition identity | `coefficient_addition` |
| Adjacent coprimality | `coefficient_adjacent_coprime` |
| Euclidean reduction of terms | `coefficient_gcd_add`, `coefficient_gcd_add_multiple` |
| Strong divisibility, including zero indices | `coefficient_strong_divisibility` |
| Preservation under a change of ring | `coefficient_map`, `coefficient_natCast` |
| Integer-coefficient gcd statement | `coefficient_integer_strong_divisibility` |

Formal file: `Continuance/ScheduledRecovery/Identities.lean`.
The shared sequence is defined in `Continuance/NumberOcean/QuadraticCarrier.lean`.
Current acceptance is recorded in the registry and verification receipt.
Independent mathematical review remains open.

[[PUB02 - Scheduled recovery proof|Scheduled recovery]] · [[PUB02 - Lag reduction proof|One-lag reduction]] · [[PUB02 - Proof Package|PUB02 index]]
