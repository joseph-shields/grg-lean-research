# PUB01 — local mirror conditions and examples

**Source:** frozen PUB01 paper.tex, lines 224–226. **Status:** each printed clause and both numerical examples are Lean checked. These details supplement [[PUB01 - Component mirror synchronization proof|Theorem 4]].

## Why even order works at odd prime powers

Let $p$ be an odd prime, $e>0$, and let the base be a unit modulo $p^e$. If its order is even, write that order as $2h$. The element $\beta^h$ is a nonidentity solution of $x^2=1$. Mathlib proves the unit group modulo an odd prime power is cyclic. In a cyclic group there are at most two solutions of $x^2=1$; here they are $1$ and $-1$, which differ since $p^e>2$. Hence $\beta^h=-1$, so the local mirror is reached. The Lean declaration odd_prime_power_even_order_reaches_mirror checks this for every odd prime and positive exponent.

## Powers of two and the endpoint

The unit $3\pmod8$ has order $2$, yet its powers alternate $1,3$, and none equals $7=-1\pmod8$. Lean checks the exact order and absence of a mirror for **all** exponents (modulo_eight_three_order; modulo_eight_three_no_mirror). At modulus $2$, every state equals its additive mirror (modulo_two_self_mirror). This is why Theorem 4 ignores an isolated factor $2$ and requires local reachability for larger powers of two.

## Printed examples

| Base and modulus | Checked local orders | Global conclusion |
| --- | --- | --- |
| $\beta=2,\ q=15=3\cdot5$ | $L_3=2,\ L_5=4$; their powers of two differ | No power of $2$ is $-1\pmod{15}$. Lean reduces every exponent modulo the actual period $4$ and checks all four residues. |
| $\beta=5,\ q=21=3\cdot7$ | $L_3=2,\ L_7=6$; both have $v_2=1$ | Their lcm is $6$, and $5^3=125\equiv-1\pmod{21}$. |

The four local-order declarations prove **least** periods by checking the period and every smaller positive exponent. binary_fifteen_no_mirror and quinary_twentyone_mirror check the stated global outcomes.

## Nonunit states

For any canonical residue $r\pmod q$, put $m=q/\gcd(r,q)$. Lean uses this shell index as the additive order of $r$, then proves for the actual update $T(r)=\beta r\pmod q$:

$$T^n(r)=-r\pmod q\quad\Longleftrightarrow\quad\beta^n=-1\pmod m.$$

This is shell_mirror_iff_reduced_modulus; it does **not** require the base to be a unit modulo $q$. For the zero state, $m=1$, and both sides hold automatically. The theorem justifies the source's reduced-shell instruction without inferring the full-modulus mirror from a nonunit state.

**Code:** Continuance/NumberOcean/MirrorDetails.lean. The computations use exact finite arithmetic inside Lean. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Unit-base shell cycles proof|Shell cycles]] · [[PUB01 - Proof Package|PUB01 result map]]
