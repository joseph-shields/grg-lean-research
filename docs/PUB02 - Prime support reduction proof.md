# PUB02 — prime support reduction proof

**Result:** Lemma 4.2, “Reduction of minimum support to primes”.

## Claim in plain language

For any two-column matrix modulo $q$, the smallest number of nonzero output
coordinates from a nonzero state difference equals the smallest such number
obtained over any prime factor of $q$.

The proof preserves the exact output positions when lifting a prime-field
difference. It therefore identifies a weakest prime factor and a nonzero
composite-modulus difference attaining the same minimum.

## Definitions and assumptions

| Symbol | Meaning |
| --- | --- |
| $q$ | Integer modulus, with $q\ge2$ |
| $M$ | Any matrix with two columns and a finite set of rows, over $R_q=\mathbb Z/q\mathbb Z$ |
| $h$ | Nonzero state difference in $R_q^2$ |
| $\operatorname{supp}(v)$ | Set of indices where the output coordinate $v_i$ is nonzero |
| $\operatorname{wt}(v)$ | Cardinality of that support set |
| $p$ | A prime dividing $q$ |
| $M_p$ | Entrywise reduction of the actual matrix $M$ modulo $p$ |
| $L_p$ | Additive lift $z\mapsto(q/p)z$ from $\mathbb F_p$ to $R_q$ |
| $N$ | Additive order of a nonzero state difference |

Both $q/p$ and $N/p$ below are **integer quotients formed before reduction**.
They do not assert that $p$ has a multiplicative inverse modulo $q$.
The lift is additive, not a ring embedding. Its multiplication compatibility
uses reduction of the matrix coefficient first.

No recurrence structure, invertible matrix, injective schedule, distinct rows
or square-free modulus is assumed. Zero output vectors are retained: if a
nonzero state difference produces zero output, the minimum is zero. The
formal domain also permits an empty finite row set.

## Exact statement

$$
\min_{h\in R_q^2\setminus\{0\}}\operatorname{wt}(Mh)
=
\min_{\substack{p\mid q\\p\text{ prime}}}
\ \min_{z\in\mathbb F_p^2\setminus\{0\}}\operatorname{wt}(M_pz).
$$

Lean defines both actual minima, including the nested minimum on the right.
It proves their domains nonempty under $q\ge2$, so the minima have witnesses.
The result is an equality of minima, not merely a bound or a list of tested moduli.

## Step 1 — construct and justify the lift

For any positive divisor $p$ of $q$, multiplying an integer representative
by $q/p$ gives a well-defined additive map from residues modulo $p$ to
residues modulo $q$. Representatives differing by $p$ have lifts differing
by $q$.

For an integer representative $a$, exact integer cancellation gives

$$q\mid(q/p)a\quad\Longleftrightarrow\quad p\mid a.$$

Thus $L_p$ is injective and preserves the zero test exactly. Applying it
coordinate by coordinate preserves a vector's nonzero status and its entire
support set.

Its range is precisely the residues killed by $p$. Indeed, $px=0$ modulo
$q$ means that $q$ divides $p$ times an integer representative of $x$.
Cancellation implies that representative is a multiple of $q/p$, which
constructs a preimage under $L_p$. Lean proves both directions of this range
criterion, then applies it to every coordinate of a vector.

These lift results hold for positive divisors; the following steps select primes.

## Step 2 — compare the actual matrix outputs

For $a\in R_q$ and $z\in\mathbb F_p$, the lift satisfies

$$aL_p(z)=L_p(a_pz),$$

where $a_p$ is the reduction of $a$. Additivity then gives

$$M L_p(z)=L_p(M_pz).$$

Since each lifted coordinate is zero exactly when its original coordinate
is zero,

$$\operatorname{supp}(M L_p(z))=\operatorname{supp}(M_pz).$$

Lean proves the actual matrix-vector equality and equality of support sets,
from which equality of support weights follows. This includes repeated rows
and zero rows.

## Step 3 — find a nonzero prime-order multiple

Every nonzero $h\in R_q^2$ has finite additive order $N>1$. The modulus
annihilates every coordinate, so $N$ divides $q$.

Choose a prime $p$ dividing $N$ and put

$$h'=(N/p)h.$$

The additive order of $h'$ is exactly $p$. Hence $h'\ne0$, $ph'=0$ and
$p\mid q$. By Step 1, $h'$ is the coordinate lift of some nonzero prime-field
vector $z$.

Multiplication cannot introduce a nonzero coordinate where $Mh$ was zero.
Linearity gives $Mh'=(N/p)Mh$, so

$$\operatorname{wt}(M_pz)=\operatorname{wt}(Mh')\le\operatorname{wt}(Mh).$$

This proves that every nonzero composite state has a prime-field counterpart
whose output weight is no greater.

## Step 4 — prove both minimum inequalities

Apply Step 3 to a state attaining the composite minimum. The inner minimum
over that chosen prime field is no greater than this counterpart's weight.
The outer minimum over prime factors is no greater than that inner minimum.
Therefore the right-hand side of the exact statement is no greater than
the left-hand side.

Conversely, choose a prime and nonzero vector attaining the nested minimum
on the right. Its coordinate lift is nonzero and has identical output
support by Steps 1 and 2. It is an admissible composite state difference,
so the composite minimum is no greater than that same weight.

The two inequalities prove equality. Lean also records the existence of a
lifted nonzero prime-field vector attaining the composite minimum.

## Worked example — a weaker prime factor

Take $q=6$ and

$$M=\begin{pmatrix}1&0\\0&1\\1&2\end{pmatrix}.$$

| Modulus | Minimum support from a nonzero state | Attaining example |
| --- | --- | --- |
| $2$ | $1$ | $(0,1)$ gives $(0,1,0)$ |
| $3$ | $2$ | $(0,1)$ gives $(0,1,2)$ |
| $6$ | $1$ | $(0,3)$ gives $(0,3,0)$ |

The modulo six example is the lift of the modulo two example by $q/p=3$.
The weaker prime factor controls the composite minimum. Lean checks each
attaining vector and the universal lower bound over every nonzero vector
in each of these finite domains, then applies a proved minimum-certificate
lemma. These are exact finite proofs checked by ordinary Lean decision
procedures. The unrestricted matrix theorem is proved separately.

## Exact Lean correspondence

All declarations below are in `Continuance.ScheduledRecovery`.

| Component | Declaration |
| --- | --- |
| Additive lift and integer representative formula | `divisorLift`, `divisor_lift_intCast`, `divisor_lift_natCast` |
| Lift injectivity and exact zero test | `divisor_lift_injective`, `divisor_lift_eq_zero_iff` |
| Exact annihilator range and vector preimages | `divisor_lift_range_iff`, `annihilated_vector_lifts` |
| Coefficient multiplication compatibility | `divisor_lift_mul` |
| Nonzero prime-order difference construction | `nonzero_prime_order_multiple` |
| Actual support set and coordinate count | `outputSupport`, `supportWeight` |
| Support contraction under multiplication | `output_support_nsmul_subset`, `support_weight_nsmul_le` |
| Injective coordinate lift | `liftVector`, `lift_vector_injective`, `lift_vector_eq_zero_iff` |
| Actual matrix reduction and commuting output | `reduceMatrix`, `matrix_lift_vector` |
| Exact support and weight preservation | `output_support_lift_vector`, `matrix_lift_support_weight` |
| Prime counterpart for every nonzero composite state | `exists_prime_reduction_weight_le` |
| Composite minimum and actual nested prime minimum | `compositeSupportWeights`, `minimumCompositeSupport`, `primeMinimumWeights`, `minimumPrimeSupport` |
| Nonempty minimisation domains | `composite_support_weights_nonempty`, `prime_minimum_weights_nonempty` |
| Full equality and lifted minimiser | `minimum_support_eq_prime_minimum`, `exists_prime_lift_attaining_minimum` |
| Worked example's full finite certificates | `minimum_support_eq_of_certificate`, `supportExampleMatrix`, `modulo6_prime_support_example` |

Formal file: `Continuance/ScheduledRecovery/PrimeSupport.lean`.
Acceptance requires a current build, full transitive axiom audit and reviewed
manuscript correspondence. Independent mathematical review remains open.
The schedule-specific separation formula still requires its own proof.

[[PUB02 - Sampling directions proof|Prime-field directions]] · [[PUB02 - Sensor recovery proof|Sensor criterion]] · [[PUB02 - Proof Package|PUB02 index]]
