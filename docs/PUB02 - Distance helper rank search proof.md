# PUB02 — distance helper rank search

**Source:** frozen `sources/PUB02/source/paper.tex` Lemma 4.1 and reference-algorithm sentence at line 405; supplied `sources/PUB02/code/recovery.py`, `prime_divisors`, `rank_of_apparition`, `state_distance` and `distance_witness` at lines 130–188. The Lean invariant is in `Continuance/ScheduledRecovery/RankSearchLoop.lean`.

## What the loop searches

For a prime $p$ and coefficient $\kappa$, the source starts two registers at $(a,b)=(0,1)$ and repeatedly assigns $(a,b)\leftarrow(b,a+\kappa b)$ modulo $p$. After $n$ updates, Lean proves the invariant

$$
(a,b)=(A_n,A_{n+1})\pmod p,
$$

where $A_0=0$, $A_1=1$ and $A_{n+2}=\kappa A_{n+1}+A_n$. Its zero test therefore succeeds exactly when the sampling rank $z_\kappa(p)$ divides $n$. The existing prime-direction theorem proves $2\le z_\kappa(p)\le p+1$. `rank_loop_first_hit` combines these facts: within the source loop's `range(1,p+2)`, the first successful index is exactly $z_\kappa(p)$, and no earlier positive iteration succeeds. This validates the **mathematical search invariant and bound** for prime inputs, including the absence of the fallback `ArithmeticError` in that typed domain.

The proof uses the actual recurrence and projective rank already checked in [[PUB02 - Sampling directions proof]]. The separate [[PUB02 - Trial division implementation proof|trial-division proof]] now proves the source-shaped factor loop for all ordinary natural inputs $q\ge2$. Python object semantics remain separate.

## Independent bounded source check

`tools/check_pub02_distance_helpers.py` loads the frozen Python file and compares it with independent direct arithmetic:

| Checked domain | Result |
| --- | ---: |
| `prime_divisors(q)` for every $q=2,\ldots,250$ | 249 exact outputs |
| `rank_of_apparition(\kappa,p)` for every prime $p<200$, $\kappa=1,\ldots,8$ | 368 exact ranks |
| Composite rank-input rejection for $p=4,\ldots,79$ | 56 rejections |
| `state_distance` on $q=2,\ldots,18$, $\kappa=1,2,3$ and 37 schedule shapes | 1,887 exact distances |
| `distance_witness` on the same settings | 1,887 nonzero attaining states |

For each distance case the independent oracle iterates the recurrence for **every nonzero state difference** in $(\mathbb Z/q\mathbb Z)^2$ and counts nonzero readings. It does not call the supplied fast-doubling, prime factorization, row, distance or witness routines. The resulting receipt `verification/computations/PUB02-distance-helpers-exact.json` binds the frozen paper, supplied code, Lean invariant and checker hashes. The finite checks provide source behavior evidence on precisely this domain; they do not certify all Python inputs or complexity.

The [[PUB02 - Distance bucket and witness proof|finite-list bucket and witness bridge]] connects observed residue counts and the exact lifted perpendicular to the mathematical separation formula. The trial-division arithmetic is now Lean checked on ordinary natural inputs; unrestricted Python semantics, `optimal_distance` and decoder support remain open.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Evidence map]]
