# PUB02 — lag reduction proof

**Result:** Corollary 2.3, “One lag controls the fibre”.

**Scope:** the model and schedule of [[PUB02 - Scheduled recovery proof]],
with at least two readings.

## Claim in plain language

A whole list of sampling lags has one effective index: their gcd.
The recurrence term at that index determines the exact number of compatible
states. For uniform sampling, that index is the spacing between samples.

## Definitions

The coefficient sequence satisfies $A_0=0$, $A_1=1$ and
$A_{n+2}=\kappa A_{n+1}+A_n$. The modulus is $q\ge2$.

Let the positive lags be $h_1,\ldots,h_{m-1}$, and define

$$d=\gcd(h_1,\ldots,h_{m-1}).$$

The previous theorem gives

$$g_{\mathcal T}=\gcd(q,A_{h_1},\ldots,A_{h_{m-1}}).$$

## Step 1 — apply strong divisibility repeatedly

The recurrence identity gives $\gcd(A_r,A_s)=A_{\gcd(r,s)}$.
Applying it to every entry of the lag list gives

$$\gcd(A_{h_1},\ldots,A_{h_{m-1}})=A_d.$$

Taking the gcd with $q$ proves

$$g_{\mathcal T}=\gcd(q,A_d).$$

The Lean induction includes the empty-list convention. The corollary uses
the nonempty case, since $m\ge2$.

## Step 2 — reduce a uniform schedule

A uniform schedule has lags $h,2h,\ldots,(m-1)h$.
Every lag is divisible by $h$, and the list contains $h$ itself.
Their gcd is therefore exactly $h$.

Consequently every attained uniform record has

$$\gcd(q,A_h)$$

compatible states, for every $m\ge2$.
Adding more readings at the same spacing preserves this ambiguity count.

## Worked example — three readings with ambiguous pairs

Set $q=30$, $\kappa=1$, and sample at times $0,3,8$.
The recurrence terms are $A_3=2$, $A_8=21$ and $A_5=5$.

| Times retained | States per attained record | Distinct attained records |
| --- | --- | --- |
| $0,3$ | $2$ | $450$ |
| $0,8$ | $3$ | $300$ |
| $3,8$ | $5$ | $180$ |
| $0,3,8$ | $1$ | $900$ |

Every row's counts are proved in Lean by specialising the universal count
formulas. The three-reading map recovers every state even though each of
its two-reading restrictions is ambiguous.

Since $21-10\cdot2=1$, the explicit inverse is

$$a=y_0,\qquad f=y_8-10y_3-3y_0\pmod{30}.$$

This formula is also proved for every state modulo 30.
For the manuscript's record $(7,29,22)$, substitution gives
$f=22-290-21\equiv11\pmod{30}$, hence the state is $(7,11)$.
The printed state and all three readings are also checked directly in Lean.

## Exact Lean correspondence

All names below belong to `Continuance.ScheduledRecovery`.

| Claim or proof step | Checked declaration |
| --- | --- |
| Complete lag-list reduction | `schedule_gcd_reduction` |
| Gcd of uniform lags | `uniform_index_gcd` |
| Uniform gcd formula | `uniform_schedule_gcd` |
| Uniform attained fibre count | `uniform_schedule_fibre_card` |
| Arbitrary schedule's reduced fibre count | `reduced_schedule_fibre_card` |
| Pair ambiguity counts | `modulo30_pair03_fibre`, `modulo30_pair08_fibre`, `modulo30_pair38_fibre` |
| Three-reading ambiguity count | `modulo30_triple_fibre` |
| Distinct-record counts | `modulo30_pair03_image`, `modulo30_pair08_image`, `modulo30_pair38_image`, `modulo30_triple_image` |
| Explicit three-reading inverse | `modulo30_triple_explicit_inverse` |
| Printed state and readings | `modulo30_worked_readings` |

Formal file: `Continuance/ScheduledRecovery/LagReduction.lean`.
Current acceptance is recorded in the registry and verification receipt.
Independent mathematical review remains open.

[[PUB02 - Recurrence and sampling proof|Recurrence identities]] · [[PUB02 - Scheduled recovery proof|Scheduled recovery]] · [[PUB02 - Proof Package|PUB02 index]]
