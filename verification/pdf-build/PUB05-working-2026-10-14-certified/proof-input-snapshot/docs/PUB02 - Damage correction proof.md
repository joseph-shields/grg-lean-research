# PUB02 — substitution and erasure correction proof

**Result:** Theorem 5.3, “Sharp substitution-and-erasure guarantee”.

## Claim in plain language

A known schedule records one residue at each labelled acquisition time.
Some labels may be erased, and up to $e$ of the remaining values may be
replaced by arbitrary residues. Every original state can be uniquely
identified from every allowed damaged record exactly when the damage
budget is smaller than the minimum separation between records:

$$2e+s<d_{\mathcal T}.$$

The factor two is necessary because one received word may spend up to
$e$ substitutions relative to **each** of two candidate states.

## Exact model and assumptions

| Symbol | Meaning |
| --- | --- |
| $q$ | Modulus with $q\ge2$ |
| $\kappa$ | Fixed recurrence coefficient, positive in the manuscript |
| $\mathcal T$ | Nonempty schedule with $m$ labelled acquisition positions |
| $C_{\mathcal T}(x)$ | Complete first-coordinate record from initial state $x\in R_q^2$ |
| $E$ | Explicit set of erased acquisition **labels**, with $\lvert E\rvert=s$ |
| $s$ | Erasure count, $0\le s\le m$ |
| $r$ | A received residue word; values at erased labels are ignored |
| $e$ | Maximum number of disagreements between $r$ and the candidate record outside $E$ |
| $d_{\mathcal T}$ | Minimum complete-record distance between distinct initial states |

The word may contain any residue at an unerased position, so substitution
values are unrestricted. An erased position retains its label, allowing
the surviving schedule to be identified. Lean's theorem works for any
finite nonempty labelled acquisition type and any natural $\kappa$; the
paper's increasing distinct times and positive coefficient are included.
There is no injectivity assumption on the original record map.

“Uniform recovery” is formalized as **at most one** state fitting every
allowed damaged word. For a word produced from an actual state within
the budgets, that state fits by assumption. Lean separately proves there
is then **exactly one** fitting state. This is the precise mathematical
meaning of identifying the sent state; no algorithmic runtime claim is
made by the existence proof.

## Step 1 — prove the sufficient bound

Suppose distinct states $x,y$ both fit the same received word. Every
position where their complete records differ lies either in the erased
set, among the received word's disagreements with $x$, or among its
disagreements with $y$. The three sets have sizes at most $s,e,e$.
Lean proves the actual finite-set inclusion and cardinality inequality

$$\operatorname{dist}(C_{\mathcal T}(x),C_{\mathcal T}(y))\le s+2e.$$

Theorem 4.3's distance is a lower bound for every distinct state pair.
If $s+2e<d_{\mathcal T}$, the two inequalities contradict each other.
Thus at most one original state can fit an allowed damaged word.

## Step 2 — construct ambiguity when the bound fails

The minimum distance is attained by some **distinct** states because
the state space is finite and $q\ge2$. Choose such a pair and let $D$
be the set of positions where their records differ, so $|D|=d_{\mathcal T}$.
Assume $d_{\mathcal T}\le2e+s$.

Choose exactly $s$ erased labels. If $|D|\le s$, make the erased set
contain every difference and fill any remaining erasures with agreeing
positions. If $s<|D|$, erase $s$ differing positions. In either case,
at most $2e$ differing positions remain visible.

Split those remaining differences into two parts, taking at most $e$
positions in the first part and at most $e$ in the second. Form the
received word from the first candidate's values on the first part and
the second candidate's values elsewhere. Outside erasures, it differs
from each candidate at no more than $e$ positions. Lean constructs
the erasure set, split and received word, then proves both candidates
fit. This is the sharp **converse** for every admitted $e$ and $s$.

When $d_{\mathcal T}=0$, two distinct states already have identical
complete records. Lean proves uniform recovery fails even at $e=s=0$.

## Small exact example

For $q=6$, $\kappa=1$ and times $(0,1,3)$, the earlier exact schedule
certificate gives $d_{\mathcal T}=1$. The nonzero difference $(0,3)$
produces $(0,3,0)$. With no damage, the inequality $0<1$ holds.
Erasing the middle label makes that difference invisible, so uniform
recovery fails at $s=1$. This illustrates the labelled-erasure model;
the general Lean proof covers all moduli and schedules in the theorem.

## Exact Lean correspondence

All declarations below are in `Continuance.ScheduledRecovery`.

| Component | Declaration |
| --- | --- |
| Complete-word differing positions and nonerased substitutions | `differingPositions`, `substitutionPositions`, `fitsDamagedRecord` |
| Pairwise damage upper bound | `differing_positions_le_damage` |
| Explicit erasure and received-word ambiguity construction | `exists_ambiguous_damaged_record` |
| Actual scheduled record and distance bridge | `sampledRecord`, `differing_positions_eq_support_weight`, `state_distance_le_pair`, `exists_states_attaining_distance` |
| Uniform unique-state condition and actual-word existence/uniqueness | `uniformStateRecovery`, `unique_state_from_allowed_record` |
| Both directions of the sharp threshold | `uniform_state_recovery_iff_distance` |
| Zero-distance failure without damage | `zero_distance_no_uniform_recovery` |

Formal file: `Continuance/ScheduledRecovery/Damage.lean`.
The distance minimum, including duplicate-codeword ambiguity, is proved
in `Separation.lean`. A current build, full transitive axiom audit and
source correspondence review are recorded in the verification receipt.
Independent mathematical review remains open.

[[PUB02 - State separation proof|Separation theorem]] · [[PUB02 - Prime powers and separation proof|Prime powers]] · [[PUB02 - Proof Package|PUB02 index]]
