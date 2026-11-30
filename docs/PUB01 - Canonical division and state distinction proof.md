# PUB01 — canonical division and state distinction

**Source:** frozen PUB01 paper.tex, lines 45–55, 70 and 74–78. **Status:** the mathematical clauses are Lean checked in the source domain $q,\beta\ge2$.

## The canonical state and digit

The paper represents the residue class modulo $q$ by one integer $0\le r<q$. The checked definitions are

$$T_a(r)=(ar)\bmod q,\qquad D_a(r)=\left\lfloor\frac{ar}{q}\right\rfloor.$$

For natural integers, Lean's division and remainder are the floor quotient and canonical remainder. The existing quotient_remainder_balance proves $ar=qD_a(r)+T_a(r)$; successor_is_valid proves $0\le T_a(r)<q$. The new digit_lt_base proves $D_\beta(r)<\beta$ whenever $r<q$, so the emitted value is one base-$\beta$ digit. The word bound word_value_fits_width similarly proves $W_k(r)<\beta^k$, so it fits the declared width after leading zero padding. Padding is a stated presentation convention, not an extra arithmetic assumption.

The update of a state is exactly the paper's multiplication in $\mathbb Z/q\mathbb Z$. The existing word_successor_is_iterate checks that repeated one-digit updates equal multiplication by $\beta^k$. The new input_residue_state and integer_input_residue_state check that the initial residue of a natural or signed integer numerator $p$ is $p\bmod q$ as a modular state. Removing the integer part of $p/q$ changes no residue.

## Additivity belongs to the state map

The already checked successor_addition proves

$$T_\beta((r+s)\bmod q)
=\bigl(T_\beta(r)+T_\beta(s)\bigr)\bmod q.$$

This is additivity of the residue-valued state map. The integer quotient uses canonical representatives and cannot satisfy the same law: quotient_not_additive proves a counterexample **for every** $q,\beta\ge2$. Take $r=q-1$ and $s=1$. Their sum is zero modulo $q$, so its emitted quotient is zero; meanwhile $D_\beta(q-1)>0$. The source's later carry formula accounts for this mismatch.

## Why the quotient and remainder are unique

Suppose $x=qd+r=qd'+r'$ with $q>0$ and both $r,r'$ in $[0,q)$. Mathlib's division identities give

$$d=x/q=d',\qquad r=x\bmod q=r'.$$

The new canonical_division_unique proves both equalities from exactly these premises. Thus the definitions at lines 74–78 and the uniqueness step used in Proposition 1 share the same canonical contract.

| Printed clause | Checked Lean declaration |
| --- | --- |
| Floor quotient, remainder and balance | emittedQuotient; successor; quotient_remainder_balance |
| Canonical range and one-digit bound | successor_is_valid; digit_lt_base |
| Input residue, iterated update, padded-width representability | input_residue_state; integer_input_residue_state; word_successor_is_iterate; word_value_fits_width |
| State additivity and quotient nonadditivity | successor_addition; quotient_not_additive |
| Uniqueness of the pair | canonical_division_unique |

**Code:** Continuance/NumberOcean/DivisionClauses.lean, with reused Division.lean, WordArithmetic.lean and WordRecovery.lean declarations. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Quotient and remainder proofs|Proposition 1 proof]] · [[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Proof Package|PUB01 result map]]
