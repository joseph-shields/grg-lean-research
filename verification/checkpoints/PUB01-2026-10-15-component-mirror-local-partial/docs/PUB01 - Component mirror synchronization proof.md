# PUB01 — component mirror synchronization proof

**Result:** Theorem 4, “Synchronization of component mirrors”. **Status:** partially formalized. The global if-and-only-if is open.

## Claim in plain language

For a unit base modulo $q$, a mirror time is a step $n$ at which $\beta^n=-1\pmod q$. The paper factors $q$ into coprime prime-power components. If each component reaches its own mirror, their local periods must align in their powers of two before one shared step can mirror all components. When they align, the paper gives $L/2$, with $L$ the least common multiple of the local periods, as the shared step.

## What Lean checks now

For any group element $x$ of order $2h$, Lean proves that the times at which $x^n=x^h$ are exactly $n\equiv h\pmod{2h}$. The half-period target has square one and is not the identity. If the specified target is the mirror, the same congruence describes all local mirror times. This is instantiated for the actual unit group of `ZMod m`, under the explicit premise that the half-power is $-1$.

Lean also checks the source's warning at modulus eight: $3^2=1\pmod8$ but $3\ne-1\pmod8$. Thus even local order by itself cannot replace the premise that $-1$ is reached, particularly for larger powers of two.

| Checked component | Lean declaration |
| --- | --- |
| Half-period congruence in any cyclic subgroup | `half_period_target_times` |
| Local mirror-time congruence under half-power reachability | `local_mirror_times` |
| Half-period target is a nonidentity involution | `half_period_target_nontrivial` |
| Actual `ZMod` unit-group instance | `zmod_unit_mirror_times` |
| Modulo-eight caveat | `modulo_eight_three_square`; `modulo_eight_three_not_mirror` |

## Exact remaining proof bridges

1. Derive the half-power reachability premise from the manuscript's assumption that each nontrivial component reaches $-1$, accounting for the ignored modulus-two component.
2. Prove that a shared solution to all local half-period congruences forces equal positive two-adic valuations of the local orders.
3. Prove the converse: equal valuations make $L/L_i$ odd, so $L/2$ satisfies every local congruence.
4. Bind the pairwise-coprime prime-power factorization to the original modulus using CRT, and prove that simultaneous local mirrors are exactly the global mirror.

The source assumes $q>2$ and $\gcd(\beta,q)=1$. No global result is claimed until all four bridges are checked.

**Code:** `Continuance/NumberOcean/MirrorTimes.lean`.

**Source:** preserved original review snapshot `PUB01/paper.tex`, Theorem 4 and proof, lines 214–227. Independent mathematical review remains open.

[[PUB01 - Proof Package|PUB01 result map]] · [[00 - Proof Packages|All proof packages]]
