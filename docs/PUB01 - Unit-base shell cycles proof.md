# PUB01 — unit-base shells and exact cycle counts

**Source:** frozen `PUB01/paper.tex`, line 212. **Status:** the shell cardinality, concrete state representation, return criterion, common least period and number of cycles are Lean checked.

## Which states belong to a shell

Assume $q>0$, $\beta>0$, $\gcd(\beta,q)=1$, and $m\mid q$. The manuscript's shell consists of states with

$$\frac{q}{\gcd(r,q)}=m.$$

Lean identifies this number with the **additive order** of the residue $r$ in $\mathbb Z/q\mathbb Z$. Mathlib's cyclic-group count then gives exactly $\varphi(m)$ states of that order. This includes $m=1$, whose only state is zero.

The concrete manuscript expression is also checked: each shell state can be written

$$r=\frac qm u\pmod q,\qquad \gcd(u,m)=1.$$

The proof takes $u=r/\gcd(r,q)$ using the canonical representative. The standard coprime quotient lemma proves the gcd claim.

## Return time and least period

After $n$ updates, $T^n(r)=\beta^n r\pmod q$. Lean proves for every state in the shell that

$$T^n(r)=r\quad\Longleftrightarrow\quad \beta^n\equiv1\pmod m.$$

Because $\beta$ is coprime to $q$, it is a unit modulo every divisor $m$. Let $L=\operatorname{ord}_m(\beta)$, defined in Lean as the order of that unit. The return test holds exactly when $L\mid n$, so **every state in this shell has least positive period $L$**. Lean also checks $L\mid\varphi(m)$.

## Counting actual cycles

Multiplication by the unit base preserves the shell. Lean restricts the actual update to its shell states and defines two states to be on the same cycle exactly when one is some forward iterate of the other. A general finite-cycle proof shows that if all points have the same positive least period $L$, each quotient class has exactly $L$ points. The quotient therefore has

$$\frac{\varphi(m)}{\operatorname{ord}_m(\beta)}$$

cycles, each of length $L$. For $m=1$, Lean separately checks period one and exactly one cycle.

## Exact Lean correspondence

| Source clause | Checked declaration |
| --- | --- |
| Shell index equals additive order; cardinality $\varphi(m)$ | `stateShell`; `state_shell_eq_add_order_filter`; `state_shell_card` |
| Representation $r=(q/m)u$ with $\gcd(u,m)=1$ | `shell_state_representation` |
| Return iff $\beta^n\equiv1\pmod m$ | `state_return_iff_order_dvd`; `shell_return_iff_pow_one` |
| Every state has least period $\operatorname{ord}_m(\beta)$ | `shell_return_iff_order_dvd`; `shell_minimal_period`; `shell_update_minimal_period` |
| Exactly $\varphi(m)/\operatorname{ord}_m(\beta)$ actual cycles | `shellCycleRel`; `shell_cycle_rel_iff`; `shell_cycle_count` |
| Index-one period and cycle | `shell_one_minimal_period`; `shell_one_cycle_count` |

**Code:** `Continuance/NumberOcean/ShellCycles.lean`. The count concerns the canonical residue shell and the actual modular update. The general finite-cycle lemma counts quotient classes of forward-orbit equivalence, including fixed points. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Prime-power transient proof|Transient and eventual image]] · [[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Proof Package|PUB01 result map]]
