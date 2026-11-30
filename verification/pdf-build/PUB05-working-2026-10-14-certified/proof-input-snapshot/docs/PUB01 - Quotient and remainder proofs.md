# PUB01 — quotient and remainder proofs

**Manuscript result:** Proposition 1, *State composition and quotient balance*.

## Definitions

Let $q$ be a positive integer. For a multiplier $a$ and a nonnegative state $r$, define

$$
T_a(r)=(ar)\bmod q,\qquad D_a(r)=\left\lfloor\frac{ar}{q}\right\rfloor.
$$

The retained state is the remainder. The emitted output is the quotient.
Together they satisfy $ar=qD_a(r)+T_a(r)$.

The manuscript uses $0\le r<q$ and positive multipliers. The Lean identities
hold for every nonnegative state and multiplier, so they include that domain.

## State composition

Multiplying a remainder by $a$ changes the full product only by a multiple
of $q$. Taking a remainder again removes that multiple. Therefore

$$
T_a(T_b(r))=(abr)\bmod q=T_{ab}(r).
$$

Since integer multiplication commutes, the same expression equals $T_b(T_a(r))$.

## Quotient composition

Start with the division identity for the first operation:

$$br=qD_b(r)+T_b(r).$$

Multiply by $a$, then divide the remaining term $aT_b(r)$:

$$
abr=q\bigl(aD_b(r)+D_a(T_b(r))\bigr)+T_a(T_b(r)).
$$

The last term is the canonical remainder of $abr$. Its coefficient of $q$
is therefore the quotient $D_{ab}(r)$. Interchanging $a$ and $b$ proves
the second equality in the manuscript.

## Example

With $q=7$, $r=5$, $b=3$ and $a=2$, the first operation gives

$$15=7\cdot2+1.$$

The second operation gives $2=7\cdot0+2$. The combined operation gives

$$30=7\cdot4+2,\qquad 4=2\cdot2+0.$$

This example illustrates the identity; the Lean proof covers the whole stated domain.

## Formal correspondence

File: `Continuance/NumberOcean/Division.lean`.

| Manuscript assertion | Lean declaration |
| --- | --- |
| Division identity | `quotient_remainder_balance` |
| Remainder lies in the state space | `successor_is_valid` |
| $T_aT_b=T_{ab}$ | `successor_composition` |
| $T_aT_b=T_bT_a$ | `successor_commutation` |
| Quotient identity, first order | `emitted_quotient_composition` |
| Quotient identity, reversed order | `emitted_quotient_composition_reversed` |

Acceptance requires the current build, axiom audit and source-bound receipt.
The status in [[PUB01 - Proof Package]] records that acceptance.

[[PUB01 - Proof Package|Return to PUB01]] · [[Proof standard|Proof and evidence labels]]
