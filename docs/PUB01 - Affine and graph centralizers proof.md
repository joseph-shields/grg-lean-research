# PUB01 — affine and graph centralizers

**Source:** frozen `paper.tex`, lines 241–252. **Status:** the affine criterion and count, general finite-permutation centralizer formula, and complete modulo-99 example are Lean checked. This is a supporting proof package; the 11 numbered PUB01 results have their own entries.

## Affine maps

The state update is $T(r)=\beta r\pmod q$. An affine map is $F(r)=ur+v\pmod q$. Subtracting $T(F(r))$ from $F(T(r))$ cancels the terms containing $r$, leaving $(1-\beta)v$. Thus, for every state,

$$F\circ T=T\circ F\quad\Longleftrightarrow\quad(\beta-1)v=0\pmod q.$$

Lean proves both directions by evaluating at zero and simplifying the general state (`affine_commutes_iff`). Translation by $v$ is bijective. Multiplication by $u$ is bijective exactly when $u$ is a unit, equivalently $\gcd(q,u)=1$ for positive $q$ (`affine_bijective_iff_unit`, `affine_bijective_iff_gcd`).

The coefficients are unique: $F(0)$ gives $v$, then $F(1)-F(0)$ gives $u$ (`affinePerm_parameters_injective`). The allowed translations are the kernel of multiplication by $\beta-1$ on $\mathbb Z/q\mathbb Z$, whose size is $\gcd(q,\beta-1)$. The units number $\varphi(q)$. An actual set of commuting affine permutations is defined, characterized, and counted:

$$\#\{F\text{ affine permutation}:FT=TF\}=\varphi(q)\gcd(q,\beta-1).$$

This is `commuting_affine_set_spec` and `commuting_affine_permutation_card`. For $q=99$ and $\beta=10$, Lean computes $\varphi(99)=60$, $\gcd(99,9)=9$, and the exact answer **540** (`mod99_commuting_affine_card`).

## All permutations of the state graph

For an invertible update on a finite set, any commuting permutation can permute cycles of equal length and rotate each cycle. The full centralizer therefore has

$$\prod_{L\ge1}L^{m_L}m_L!$$

members, where $m_L$ counts cycles of length $L$. `graph_centralizer_cycle_product` derives this from Mathlib's centralizer cardinality theorem. Mathlib's `cycleType` omits fixed states, so the Lean formula writes the $L=1$ contribution separately as the factorial of the fixed-state count. The result is equivalent to the displayed all-length product.

For the **actual** update $r\mapsto10r\pmod{99}$, Lean proves that ten is a unit and the update squared is the identity. Fixed states solve $9r=0\pmod{99}$, giving nine states. Since the carrier has 99 states, the other 90 form 45 two-cycles (`mod99_fixed_card`, `mod99_cycle_type`). Substitution gives

$$\#C(T)=9!\,2^{45}\,45!.$$

`commuting_affine_subgraph_centralizer` proves every counted affine permutation belongs to this full centralizer. `mod99_graph_centralizer_strictly_larger` proves its count exceeds 540. Consequently the graph centralizer contains commuting permutations that do not preserve affine arithmetic.

| Source clause | Checked Lean declaration |
| --- | --- |
| Affine commutation and permutation conditions | `affine_commutes_iff`; `affine_bijective_iff_gcd` |
| Exact affine parameter classification and count | `commuting_affine_set_spec`; `commuting_affine_permutation_card` |
| Base-ten modulo-99 affine count | `mod99_commuting_affine_card` |
| Full finite graph formula | `graph_centralizer_cycle_product` |
| Modulo-99 inventory and graph count | `mod99_fixed_card`; `mod99_cycle_type`; `mod99_graph_centralizer_card` |
| Affine inclusion and strict graph enlargement | `commuting_affine_subgraph_centralizer`; `mod99_graph_centralizer_strictly_larger` |

**Code:** `Continuance/NumberOcean/AffineCentralizer.lean`. The exact finite proof needs no Monte Carlo simulation. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Proof Package|PUB01 result map]]
