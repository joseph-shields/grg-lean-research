# PUB02 — fast doubling for recurrence coefficients

**Frozen claim:** `sources/PUB02/source/paper.tex`, line 405: the recurrence terms used by the reference software are evaluated by exact fast doubling. **Supplied routine:** `sources/PUB02/code/recovery.py`, `sequence_pair`, lines 47–60. The source files remain frozen.

## What the routine computes

Let $A_0=0$, $A_1=1$, and $A_{n+2}=\kappa A_{n+1}+A_n$. The routine maintains the adjacent pair $(a,b)=(A_n,A_{n+1})$. For the next binary digit it forms

$$
E=a(2b-\kappa a),\qquad O=a^2+b^2.
$$

Lean proves $E=A_{2n}$ and $O=A_{2n+1}$ for **every** $n\ge0$ in a commutative ring. A zero digit selects $(E,O)$; a one digit selects $(O,\kappa O+E)=(A_{2n+1},A_{2n+2})$. These are the two branches of the supplied Python loop.

## Why every index works

`fast_doubling_fold_correct` proves an invariant after **every** processed bit: the held pair is the recurrence pair at the binary prefix read so far. `binary_value_bits_reverse` proves that reversing Lean's least significant first bit list gives the usual most significant first value. Python represents zero with the single character `0`; `sourceBinaryBits` and `source_binary_bits_value` include that edge case explicitly. Thus `fast_pair_source_bits_correct` proves the complete abstract loop returns $(A_n,A_{n+1})$ for every natural $n$.

When `q` is supplied, Python reduces both coordinates modulo $q$ after each step. `fast_pair_source_bits_modulus` proves the same loop in $\mathbb Z/q\mathbb Z$ equals the reductions of the two exact recurrence coefficients. The even branch's intermediate subtraction is valid in that ring, so reduction at each step does not change the final residues.

| Scope | Checked declaration |
| --- | --- |
| Both doubling identities | `coefficient_double_even`, `coefficient_double_odd` |
| One source branch and every bit prefix | `fast_doubling_step_correct`, `fast_doubling_fold_correct` |
| Binary digit order and zero input | `binary_value_bits_reverse`, `source_binary_bits_value` |
| Every natural index | `fast_pair_source_bits_correct` |
| Per-step modular reduction | `fast_pair_source_bits_modulus` |

The formal file is `Continuance/ScheduledRecovery/FastDoubling.lean`, imported by `Continuance.lean`. The proof uses the existing recurrence addition identity and exact ring arithmetic; no numerical tolerance is involved.

## Independent source-code check and limit

`python3 tools/check_pub02_fast_doubling.py` imports the supplied Python function and compares it with an independent direct recurrence for **771** exact integer cases and independent $2\times2$ matrix exponentiation for **4,065** modular cases, including indices with up to **128 bits**. Its source-hashed receipt is `verification/computations/PUB02-fast-doubling-exact.json`. These are bounded implementation checks, while the Lean theorem covers the abstract digit loop for all natural indices.

The Python-to-Lean correspondence uses the standard Python meanings of `bin(n)[2:]`, integer arithmetic and `% q` for validated $n\ge0$, $\kappa\ge1$, $q\ge2$. Python runtime semantics, cache behavior, invalid-input exceptions and the rest of `recover_exact` are not formalized here. The checked recurrence pair closes the mathematical prerequisite for the previously proved `backward` formula; end-to-end Python inverse refinement remains open.

[[PUB02 - Scheduled recovery proof|Scheduled inverse]] · [[PUB02 - Supporting claims and evidence|Paper-level evidence]] · [[PUB02 - Proof Package|PUB02 package]]
