# PUB02 — complete-period table proof

**Status:** The three finite cases in Table 2 are Lean checked. This page
explains a supporting table, separate from the eleven numbered PUB02 results.

## What is being counted

At modulus $p$, the state is a pair in $(\mathbb Z/p\mathbb Z)^2$. The sensor
reads the first register after each recurrence update. For a stated period
$L$, `completePeriodWeight` counts nonzero readings at times
$0,1,\ldots,L-1$. `completePeriodWeightCount` counts **every** initial state
whose complete record has a specified weight. The zero state is included.

| Modulus $p$ | First row return $L$ | First scalar zero $z$ | Minimum state distance $d$ | Complete-period weight counts |
| --- | ---: | ---: | ---: | --- |
| 7 | 16 | 8 | 14 | $0:1,\ 14:48$ |
| 11 | 10 | 10 | 9 | $0:1,\ 9:100,\ 10:20$ |
| 19 | 18 | 18 | 17 | $0:1,\ 17:324,\ 18:36$ |

The counts sum to $p^2$ in each row: $49$, $121$ and $361$ states. Lean also
checks directly that no state has an unlisted weight. The separate
first-return certificates show that $L$ is the **first positive** time when
the actual sampling row returns to $(1,0)$; the first-zero certificates show
no earlier positive zero. Thus the table does not merely use an arbitrary
record length.

## How the finite proof works

The definitions call the same `sampledRecord`, `supportWeight` and
`scheduleStateDistance` functions used in the general PUB02 development.
For each prime, Lean evaluates finite propositions with ordinary `decide`:
all states for the weight counts and classes, all nonzero differences for the
distance lower bound, and each earlier index for rank and period. An explicit
nonzero state difference, $(1,0)$, attains each stated distance. The existing
`minimum_support_eq_of_certificate` theorem connects these finite checks to
the actual minimum distance definition. The proof terms are checked by Lean's
kernel and included in the transitive axiom audit.

This is an exact proof for these three finite inputs. It does not assert a
new formula for every prime or certify the paper's Python implementation.
The independent direct-enumeration receipt uses a separate, simple recurrence
and agrees on the table values; see
[[PUB02 - Supporting claims and evidence|supporting evidence]].

## Exact Lean correspondence

All declarations are in `Continuance/ScheduledRecovery/PeriodTables.lean` under
`Continuance.ScheduledRecovery`.

| Table part | Modulo 7 | Modulo 11 | Modulo 19 |
| --- | --- | --- | --- |
| Weight multiplicities | `modulo7_complete_period_weights` | `modulo11_complete_period_weights` | `modulo19_complete_period_weights` |
| No other weights | `modulo7_complete_period_weight_classes` | `modulo11_complete_period_weight_classes` | `modulo19_complete_period_weight_classes` |
| Minimum distance | `modulo7_complete_period_distance` | `modulo11_complete_period_distance` | `modulo19_complete_period_distance` |
| First scalar zero | `modulo7_complete_period_rank` | `modulo11_complete_period_rank` | `modulo19_complete_period_rank` |
| First sampling-row return | `modulo7_complete_period_length` | `modulo11_complete_period_length` | `modulo19_complete_period_length` |

Run `python3 tools/verify.py` from the proof-tree root for the full Lean
build, axiom audit, statement binding and link/source checks. The independent
finite enumeration can be rerun with `python3 tools/check_pub02_support.py`.

[[PUB02 - Proof Package|PUB02 results]] · [[PUB02 - Supporting claims and evidence|Other supporting claims]] · [[Proof standard|Evidence labels]]
