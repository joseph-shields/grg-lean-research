# PUB01 — signed carry and forward shift

**Source:** frozen `paper.tex`, lines 359–381. **Status:** the unnumbered signed-carry definition and forward-shift equations are Lean checked. The two local carry-to-digit equations in Theorem 8 have their separate [[PUB01 - Carry transfer proof|numbered proof]].

## From a modular recurrence to an integer carry

Let $r_n$ be ordinary integer representatives, let $q>0$, and set

$$P(x)=x^D-\sum_{j=0}^{D-1}c_jx^j.$$

At position $n$, the statement that $P(T)$ vanishes modulo $q$ is precisely

$$r_{n+D}\equiv\sum_{j=0}^{D-1}c_jr_{n+j}\pmod q.$$

`carry_integral_iff_modular_recurrence` proves this is equivalent to $q$ dividing the **signed** numerator $\sum c_jr_{n+j}-r_{n+D}$. The earlier checked `signedWrapCarry` therefore gives an integer

$$C_n=\frac{\sum_{j=0}^{D-1}c_jr_{n+j}-r_{n+D}}q.$$

This is an equality of ordinary integers; reducing the recurrence modulo $q$ alone loses the value of $C_n$.

## What the shift notation means

The forward shift acts on integer sequences by $(Ef)_n=f_{n+1}$. Lean defines `forwardSequenceShift` and proves $(E^jf)_n=f_{n+j}$ for every $j,n$. It then defines `polynomialShiftAction` from the exact printed coefficients and proves

$$(P(E)f)_n=f_{n+D}-\sum_{j=0}^{D-1}c_jf_{n+j}.$$

`baseMinusShift` and `shiftMinusBase` are the explicit pointwise operators $\beta-E$ and $E-\beta$. With integral carries at all required positions, the checked identities are

$$P(E)r=-qC,\qquad qd=(\beta-E)r,\qquad P(E)d=(E-\beta)C.$$

`polynomial_shift_state_eq_neg_carry` proves the first equation. `polynomial_shift_digit_eq_shift_carry` derives the third from the existing local carry-to-digit theorem, using the ordinary integer quotient balance.

## Binding to the actual remainder machine

`actualRemainderSequence` iterates the source update $r\mapsto\beta r\bmod q$, and `actualDigitSequence` emits its integer quotient at each step. For a canonical starting state, `actual_remainder_canonical` keeps every representative in $[0,q)$. `actual_digit_balance` proves $qd_n=\beta r_n-r_{n+1}$ directly from the quotient-remainder identity.

`actual_recurrence_carry_shift_system` assembles the three displayed operator equations on these **actual** trajectories when the modular polynomial recurrence holds at every position. Theorem 8 remains the local version requiring integrality only at $n$ and $n+1$. Neither theorem assumes that a congruence is already an equality of chosen integer representatives.

| Source clause | Checked Lean declaration |
| --- | --- |
| Modular recurrence exactly gives an integral signed carry | `carry_integral_iff_modular_recurrence`; `signedWrapCarry` |
| Forward shift and powers use $f_{n+j}$ | `forward_sequence_shift_iterate` |
| The printed monic $P(E)$ expands with the stated sign | `polynomial_shift_action_apply` |
| State and digit operator equations | `polynomial_shift_state_eq_neg_carry`; `polynomial_shift_digit_eq_shift_carry` |
| Actual remainder/digit path and all-position assembly | `actual_digit_balance`; `actual_recurrence_carry_shift_system` |

**Code:** `Continuance/NumberOcean/CarryOperator.lean`, using the numbered result in `Carry.lean`. The proof is exact integer algebra; simulation is unnecessary. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Proof Package|PUB01 result map]]
