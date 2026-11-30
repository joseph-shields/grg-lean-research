# PUB02 — scheduled recovery proof

**Result:** Theorem 2.2, “Scheduled fibres and recovery”.

**Scope:** integer coefficient $\kappa\ge1$, modulus $q\ge2$, and a nonempty
schedule of known, increasing acquisition indices.

## Claim in plain language

The sampling times determine exactly how many states give the same complete
record. A gcd of the modulus and the lag coefficients gives that ambiguity.
When the gcd is one, an integer Bézout combination reconstructs the state.

## Definitions

| Symbol | Meaning |
| --- | --- |
| $x=(a,f)$ | Initial state in $(\mathbb Z/q\mathbb Z)^2$ |
| $U$ | Update $(a,f)\mapsto(f,a+\kappa f)$ |
| $A_n$ | Sequence $A_0=0$, $A_1=1$, $A_{n+2}=\kappa A_{n+1}+A_n$ |
| $t_0<\cdots<t_{m-1}$ | Known acquisition indices |
| $h_i=t_i-t_0$ | Positive lags for $1\le i<m$ |
| $y_{t_i}$ | First coordinate after $t_i$ updates |
| $\mathcal C_{\mathcal T}(x)$ | Vector containing all $m$ readings |
| $g_{\mathcal T}$ | $\gcd(q,A_{h_1},\ldots,A_{h_{m-1}})$; $q$ for one reading |

A **fibre** is the set of states producing a particular record.
An **attained record** is produced by at least one state.
The **kernel** is the fibre of the all-zero record.

## Step 1 — move to the first acquisition time

Each update is invertible, so $U^{t_0}$ is a bijection.
Write the state at that time as $(a_0,f_0)$.
The first reading gives $a_0$ directly.

Moving to this time changes neither the number of compatible states nor
whether recovery is possible.

## Step 2 — identify the record kernel

For a zero record, the first coordinate is $a_0=0$.
The matrix-power identity then reduces every later zero reading to

$$A_{h_i}f_0=0\pmod q.$$

Every solution for $f_0$ determines exactly one kernel state $(0,f_0)$
at the first acquisition time. This is an explicit bijection in Lean.

## Step 3 — combine the congruences into one gcd

If an integer divides two weights, annihilation by that integer implies
annihilation by both weights. Conversely, Bézout's identity expresses their
gcd as an integer combination of the two weights.
Thus their two annihilation conditions are equivalent to annihilation by
their gcd.

Applying this argument to the modulus and every lag coefficient gives

$$A_{h_i}f_0=0\text{ for every }i
\quad\Longleftrightarrow\quad g_{\mathcal T}f_0=0\pmod q.$$

Multiplication by a residue $g$ has kernel size $\gcd(q,g)$.
Since $g_{\mathcal T}\mid q$, this size is exactly $g_{\mathcal T}$.
For a one-reading schedule there are no lag constraints, and the size is $q$.

## Step 4 — count each attained fibre and the image

The record map is additive. If $x$ produces a chosen record, translation by
$x$ gives a bijection from the kernel to that record's fibre.
Every attained record therefore has exactly $g_{\mathcal T}$ preimages.

There are $q^2$ possible states, so

$$|\operatorname{im}\mathcal C_{\mathcal T}|=q^2/g_{\mathcal T}.$$

The division is exact. Full recovery holds exactly when $g_{\mathcal T}=1$.
An unattained record has no preimages; the positive fibre count applies to
attained records only.

## Step 5 — construct the inverse

Bézout's identity supplies integers $c_0,c_1,\ldots,c_{m-1}$ such that

$$c_0q+\sum_{i=1}^{m-1}c_iA_{h_i}=1$$

when $g_{\mathcal T}=1$. Subtract the known first-coordinate contribution:

$$b_i=y_{t_i}-A_{h_i-1}a_0=A_{h_i}f_0\pmod q.$$

Multiplying by the chosen coefficients and summing gives

$$f_0=\sum_{i=1}^{m-1}c_ib_i\pmod q.$$

The $c_0q$ term vanishes modulo $q$. Finally, apply $U^{-t_0}$ to $(a_0,f_0)$.
Lean proves existence of the integer coefficients, checks the reconstruction
formula, and identifies the reverse time shift with repeated predecessor updates.
The proof returns the original state for every attained record.

The source's final $U^{-t_0}$ step has a closed form. With
$a=A_{t_0}$, $b=A_{t_0+1}$ and earliest-time state $(x,y)$, it is

$$
B_{t_0}(x,y)=(-1)^{t_0}
\bigl(bx-ay,\;-ax+(b-\kappa a)y\bigr).
$$

At time zero this is the identity. Advancing the time by one applies the
predecessor $(x,y)\mapsto(y-\kappa x,x)$; the recurrence
$A_{n+2}=\kappa A_{n+1}+A_n$ makes the displayed formula obey that same step.
Lean proves `backward_formula_eq_reverse_iterate`, then identifies the formula
with the inverse of the actual first-time shift and with the final step of
`recoverSchedule`. The supplied Python `backward` function uses these exact
two coordinates after `sequence_pair` supplies $(A_n,A_{n+1})$ modulo $q$.
[[PUB02 - Fast doubling implementation proof|The binary-loop proof]] now checks
that pair for every valid index and modulus at the mathematical level, with
bounded independent comparisons of the supplied code. Python runtime and
unrestricted `recover_exact` control flow still need separate review.

For a supplied record, reconstruct a candidate and replay all its acquisition
indices. Equality with the supplied vector holds exactly when that record
is attained. Lean proves this consistency criterion; recovery is not assumed
to validate arbitrary input vectors.

## Matching the manuscript's record

Lean first stores the first reading and the later readings as a pair.
An explicit additive equivalence joins them into the finite vector with $m$
slots used in the manuscript. The first and every later slot are proved to
be the sensor reading at the actual acquisition index.
Fibre size, image size, injectivity and the inverse are also checked for
this finite-vector representation.

The formal result admits nonnegative coefficients and arbitrary lag lists,
including repeated or zero lags. The manuscript's positive coefficient and
increasing schedule are included without adding assumptions.

## Exact Lean correspondence

All names below belong to `Continuance.ScheduledRecovery`.

| Claim or proof step | Checked declaration |
| --- | --- |
| Invertible time shift | `shiftEquiv`, `shift_equiv_iterate`, `shift_equiv_reverse_iterate` |
| Lag kernel characterisation | `lag_record_kernel`, `lagKernelEquiv` |
| Combine annihilator conditions | `gcd_annihilator`, `common_annihilator` |
| Gcd divides the modulus | `common_divisor_dvd_modulus` |
| Exact scheduled fibre count | `schedule_record_fibre_card` |
| Exact scheduled image size | `schedule_record_image_card` |
| Recovery iff gcd is one | `schedule_record_injective_iff` |
| Integer coefficients exist | `common_divisor_bezout`, `schedule_bezout` |
| Explicit earliest-time reconstruction | `recover_lag_from_bezout` |
| Full scheduled reconstruction | `recover_schedule_from_bezout`, `exists_schedule_recovery` |
| Closed reverse-time formula | `backwardFormula`, `backward_formula_eq_reverse_iterate`, `backward_formula_eq_shift_inverse`, `recover_schedule_uses_backward_formula` |
| Pair-to-vector equivalence | `recordVectorEquiv` |
| Actual vector acquisition times | `vector_schedule_first_reading`, `vector_schedule_later_reading` |
| Vector fibre/image/criterion | `vector_schedule_fibre_card`, `vector_schedule_image_card`, `vector_schedule_injective_iff` |
| Vector reconstruction | `recover_vector_schedule_from_bezout` |
| Replay checks exact record consistency | `schedule_record_consistency_iff` |

Formal file: `Continuance/ScheduledRecovery/Fibres.lean`.
The scalar kernel count reuses `Continuance/NumberOcean/DualModular.lean`.
Current acceptance is recorded in the registry and verification receipt.
Independent mathematical review remains open.

[[PUB02 - Recurrence and sampling proof|Recurrence identities]] · [[PUB02 - Lag reduction proof|Lag reduction and worked example]] · [[PUB02 - Proof Package|PUB02 index]]
