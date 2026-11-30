# PUB01 — quadratic evaluation and scalar fibres

**Source:** frozen `paper.tex`, lines 505–512. **Status:** all printed mathematical clauses in this paragraph are Lean checked.

## Fibonacci specialization

`recurrenceCoefficient κ` has initial values $A_0=0$, $A_1=1$ and rule $A_{n+2}=\kappa A_{n+1}+A_n$. `recurrenceCoefficient_one_eq_fib` proves that setting $\kappa=1$ gives Mathlib's Fibonacci number at **every** index, rather than just matching initial examples. `fibonacci_operator_power` substitutes these coefficients into the already checked positive-power identity for the actual two-coordinate update. Other values of $\kappa$ retain the stated recurrence definition and the general power theorem.

## When evaluation is a ring map

Write $\mathcal A_\kappa=\mathbb Z[t]/(t^2-\kappa t-1)$ and fix a residue $\beta\in\mathbb Z/q\mathbb Z$. `integer_quadratic_eval_iff` proves that a ring homomorphism $\mathcal A_\kappa\to\mathbb Z/q\mathbb Z$ sending $t$ to $\beta$ exists **if and only if**

$$\beta^2=\kappa\beta+1\pmod q.$$

In the forward direction the quotient relation must remain true after applying the map. In the reverse direction the root equation makes evaluation of the defining polynomial zero, so `AdjoinRoot.lift` gives the ring map. This is the precise universal-property meaning of “well-defined evaluation.” `quadratic_evaluation_reads_pair` proves that this map sends the quotient element $a+ft$ to $a+\beta f$ modulo $q$.

## Update and information loss

`scalarProjection` is $\Pi_\beta(a,f)=a+\beta f$. Without assuming the root equation, `scalar_projection_discrepancy` calculates

$$\Pi_\beta(U_\kappa(a,f))-\beta\Pi_\beta(a,f)
  =(1+\kappa\beta-\beta^2)f.$$

The root equation makes this zero, and `scalar_projection_intertwines` gives $\Pi_\beta U_\kappa=T_\beta\Pi_\beta$, where $T_\beta(r)=\beta r$. This is a scalar image of the pair update; it does not identify a scalar reading with the full pair.

For any target reading $r$ and any choice of $f\in\mathbb Z/q\mathbb Z$, exactly one pair reads to $r$: $(r-\beta f,f)$. `scalarProjectionFibreEquiv` proves this correspondence as an equivalence, independent of whether $\beta$ is a root. When $q>0$, `scalar_projection_fibre_card` gives **exactly $q$ pairs per reading**, and `modular_pair_card` gives $q^2$ pairs overall. The retained coordinate $f$ allows full recovery; the later dual-reading proof analyzes when two scalars suffice.

| Frozen clause | Checked declaration |
| --- | --- |
| $\kappa=1$ gives Fibonacci coefficients in the power identity | `recurrenceCoefficient_one_eq_fib`, `fibonacci_operator_power` |
| Evaluation $t\mapsto\beta$ exists exactly under the root congruence | `integer_quadratic_eval_iff` |
| Evaluation of $a+ft$ is $a+\beta f$ | `quadratic_evaluation_reads_pair` |
| Exact discrepancy and intertwining | `scalar_projection_discrepancy`, `scalar_projection_intertwines` |
| $q$ preimages of each scalar value among $q^2$ pairs | `scalarProjectionFibreEquiv`, `scalar_projection_fibre_card`, `modular_pair_card` |

**Code:** `Continuance/NumberOcean/QuadraticEvaluation.lean`; it imports the checked quotient, recurrence and modular-carrier modules. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Polynomial quotient proof|Quotient and normal form]] · [[PUB01 - Dual recovery proof|Full recovery]] · [[PUB01 - Proof Package|PUB01 result map]]
