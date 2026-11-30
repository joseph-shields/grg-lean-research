# PUB01 — carry transfer proof

**Manuscript result:** Theorem 8, *Carry-to-digit transfer*.

## Definitions and assumptions

Let $q$ be a positive modulus and $\beta$ the base. The remainder sequence
$r_n$ and emitted digit sequence $d_n$ satisfy

$$qd_n=\beta r_n-r_{n+1}.$$

For integer coefficients $c_0,\ldots,c_{D-1}$, define the signed carry

$$C_n=\frac{\sum_{j=0}^{D-1}c_jr_{n+j}-r_{n+D}}{q}.$$

The theorem requires this carry to be integral at both $n$ and $n+1$.
In Lean, integrality is expressed by divisibility of the numerator by $q$.
Exact integer division then proves the state balance

$$r_{n+D}=\sum_{j=0}^{D-1}c_jr_{n+j}-qC_n.$$

## Proof of the digit identity

Multiply the desired digit residual by $q$ and substitute the digit balance:

$$
q\left(d_{n+D}-\sum_{j=0}^{D-1}c_jd_{n+j}\right)
=\beta\left(r_{n+D}-\sum_{j=0}^{D-1}c_jr_{n+j}\right)
-\left(r_{n+D+1}-\sum_{j=0}^{D-1}c_jr_{n+j+1}\right).
$$

The first bracket is $-qC_n$. The second is $-qC_{n+1}$. Thus

$$
q\left(d_{n+D}-\sum_{j=0}^{D-1}c_jd_{n+j}\right)
=q(C_{n+1}-\beta C_n).
$$

Since $q\ne0$, cancellation gives the stated identity. Keeping the carries
is essential: a modular recurrence alone discards these integer multiples.

## Nonzero-carry example

In base ten modulo $89$, the states at positions $4,5,6,7$ are
$32,53,85,49$. For the recurrence with coefficients $(1,1)$,

$$C_4=(32+53-85)/89=0,\qquad C_5=(53+85-49)/89=1.$$

The digits at positions $4,5,6$ are $3,5,9$. Therefore

$$9-5-3=1=C_5-10C_4.$$

This illustrates why the visible digits need not satisfy the recurrence
without a carry correction.

## Formal correspondence

File: `Continuance/NumberOcean/Carry.lean`.

| Proof step | Lean declaration |
| --- | --- |
| Carry numerator and exact integer quotient | `carryNumerator`, `signedWrapCarry` |
| Integral carry gives the state balance | `state_carry_balance` |
| Two state balances give the digit residual | `carry_to_digit_transfer` |
| Both integrality assumptions give the manuscript identity | `integral_carries_to_digits` |

The formal proof allows any nonzero integer modulus. The manuscript's
positive modulus is a special case. Finite sums include exactly the
indices $0,\ldots,D-1$.

[[PUB01 - Proof Package|Return to PUB01]] · [[Proof standard|Proof and evidence labels]]
