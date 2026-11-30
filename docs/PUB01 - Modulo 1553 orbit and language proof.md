# PUB01 — complete orbit and word language modulo 1553

**Source:** Section “An exact boundary between local words and whole paths,” `PUB01/paper.tex`, lines 329–348. **Status:** the full nonzero orbit, the width formula for every $k\ge0$, and the stated zero-word example are Lean checked.

## The orbit certificate

The update is $r\mapsto10r\bmod1553$, starting at $r=1$. Since $1552=2^4\cdot97$, it is enough to check

$$10^{1552}\equiv1,\qquad10^{776}\not\equiv1,\qquad10^{16}\not\equiv1\pmod{1553}.$$

The last two powers have residues 1552 and 1165. Lean checks these exact modular calculations and applies the prime-factor order criterion, proving that 10 has order 1552 modulo 1553. The first 1552 powers are distinct. Ten is coprime to 1553, so none is zero; there are exactly 1552 nonzero residues. Lean therefore proves that this power orbit is **all** nonzero states and that each power is the corresponding iterate of the manuscript’s remainder update.

## Every word count

Write $N_k$ for the number of distinct width-$k$ quotient words on that orbit. Lean proves

$$N_k=\min(10^k,1552)\qquad\text{for every }k\ge0.$$

For $k\le3$, $10^k<1553$. The full-space [[PUB01 - Word bins and balance proof|bin theorem]] shows that every valid word has a state. A positive state produces each nonzero word; state 1 produces word zero. The complete orbit contains every positive state, so all $10^k$ words occur. For $k\ge4$, $10^k\ge1553$. The checked [[PUB01 - Word resolution and joint recovery proof|word-recovery theorem]] makes the word map injective on all states, so the 1552 orbit states give 1552 different words. The Lean theorem covers all widths; the supplied source test and figure data separately list widths 1–8.

## Why the graph permits an impossible string

State 1 prints a zero digit and moves to state 10, which also prints zero. Thus the one-digit projected graph has an edge $0\to0$. The three-digit word `000` occurs: state 1 has $\lfloor1000/1553\rfloor=0$. Every positive orbit state has a four-digit word at least $\lfloor10000/1553\rfloor=6$, and state 1 attains `0006`. In particular `0000` is absent, although the local graph can traverse its zero self-loop repeatedly. A separate Lean theorem rules out four consecutive zero digits from **any positive initial state**, so the graph path has no compatible underlying state history.

## Exact Lean correspondence

| Source claim | Checked declaration |
| --- | --- |
| Exact modular residues, multiplicative order and 1,552 distinct powers | `mod1553_order_certificate`; `mod1553_order`; `mod1553_orbit_card` |
| Powers are all nonzero states and are actual update iterates | `mod1553_orbit_all_nonzero`; `mod1553_orbit_matches_successor`; `mod1553_orbit_values` |
| Every short word occurs and all-width count formula | `mod1553_small_word_attained`; `mod1553_language_count`; `mod1553_orbit_language_count` |
| `000` occurs, `0000` does not, and `0006` is least | `mod1553_three_digit_zero_attained`; `mod1553_four_digit_zero_absent`; `mod1553_four_digit_word_lower_bound`; `mod1553_four_digit_six_attained` |
| One-digit graph has a zero self-loop | `mod1553_one_digit_zero_self_edge` |
| Four successive zero digits have no positive-state lift | `mod1553_no_four_zero_digits` |

**Code:** `Continuance/NumberOcean/Mod1553Language.lean`. The [[PUB01 - Finite word-history lift proof|finite-history lift proof]] also checks that `000` survives and `0000` leaves no compatible nonzero-state candidate. The original source test `test_03_word_language_and_recovery` and `data/language_1553.csv` are separate exact finite checks for widths 1–8. `tools/pub01_language_1553_exact.py` independently recomputes the complete orbit and those eight figure rows; its current source-bound receipt is `verification/computations/PUB01-language-1553-exact.json`. These computations are not the basis of the all-width Lean proof. Independent mathematical review and further supporting-claim inventory remain open.

[[PUB01 - Proof Package|PUB01 result map]] · [[PUB01 - Word bins and balance proof|Full-space bins]] · [[PUB01 - Future equivalence proof|Future-equivalence theorem]] · [[00 - Proof Packages|All proof packages]]
