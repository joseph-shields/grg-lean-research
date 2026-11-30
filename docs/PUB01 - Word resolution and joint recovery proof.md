# PUB01 — word resolution and joint recovery proof

**Result:** Theorem 5. **Status:** Lean checked for a positive modulus, positive base and any finite family of simultaneous modular multipliers.

## Claim in plain language

A state is one of the integers $0,\ldots,q-1$. A block of $k$ base-$\beta$ digits is the quotient

$$W_k(r)=\left\lfloor\frac{\beta^k r}{q}\right\rfloor.$$

Lean proves that this word identifies every state exactly when $\beta^k\ge q$. When it does, an attained word recovers its state by $r=\lceil qW_k(r)/\beta^k\rceil$. At **every** width, retaining the successor as well gives

$$r=\frac{qW_k(r)+T^k(r)}{\beta^k}.$$

For a finite family of readings $F(r)=(a_i r\bmod q)_i$, let $g=\gcd(q,a_1,\ldots,a_m)$. Every output that actually occurs has exactly $g$ preimages. All states are resolved exactly when $g=1$. This includes the empty family: its one output has all $q$ states as preimages.

## Why each step holds

1. **Word threshold.** If $\beta^k<q$, states 0 and 1 both print zero. If $\beta^k\ge q$, the quotient and remainder equation puts the state at the first integer at or above $qW_k(r)/\beta^k$. Lean proves the ceiling equality, then uses it as a left inverse to prove injectivity.
2. **Word plus successor.** The checked quotient–remainder balance says $qW_k(r)+T^k(r)=\beta^k r$. A separate iteration lemma proves that the remainder after multiplication by $\beta^k$ really is the $k$-fold one-digit update $T^k(r)$.
3. **Joint readings.** A candidate is in the joint kernel exactly when every $a_i r$ vanishes modulo $q$. The finite gcd distributes over multiplication by $r$, so this is exactly the kernel of multiplication by the coefficient gcd. The already checked scalar-kernel theorem gives its size $\gcd(q,a_1,\ldots,a_m)$. Each attained fibre is a translate of that kernel. Kernel size one is equivalent to injectivity.

The Lean word state type `Fin q` is precisely the canonical integer set $X_q$. The joint state type `ZMod q` is the same residue space as an additive group. Coefficients in the checked joint map are natural-number representatives; every modular multiplier has such a representative, and the gcd with $q$ is unchanged by reduction modulo $q$. The source assumes $q,\beta\ge2$; the proof works for $q,\beta>0$.

## Exact Lean correspondence

| Source clause | Checked declaration |
| --- | --- |
| $W_k$ and $T^k$ on canonical states | `wordValue`; `wordSuccessor`; `successor_iterate_is_power`; `word_successor_is_iterate` |
| Injective exactly at $\beta^k\ge q$ | `word_not_injective_below`; `word_injective_of_span`; `word_injective_iff` |
| Ceiling recovery of an attained word | `word_recover_ceil`; `word_recover_source` |
| Recovery from word and successor at every width | `word_balance`; `word_successor_recover` |
| Joint kernel and its gcd count | `simultaneous_zero_iff_gcd_zero`; `simultaneous_kernel_eq_gcd`; `simultaneous_kernel_card` |
| Every attained fibre has $g$ states | `simultaneous_fibre_card` |
| Full joint recovery iff $g=1$ | `simultaneous_injective_iff_gcd_one` |
| All numbered clauses together | `word_resolution_and_joint_recovery` |

**Code:** `Continuance/NumberOcean/WordRecovery.lean`. The proof uses exact arithmetic and finite group structure. The later unnumbered [[PUB01 - Word bins and balance proof|full-space bin-count formula and balance]] are checked separately. Orbit-restricted examples remain separate; no empirical validation or independent review is implied.

**Source:** preserved original review snapshot `PUB01/paper.tex`, Theorem 5 and proof, lines 265–284.

[[PUB01 - Proof Package|PUB01 result map]] · [[00 - Proof Packages|All proof packages]]
