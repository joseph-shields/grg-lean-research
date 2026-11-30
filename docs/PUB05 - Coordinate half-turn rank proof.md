# PUB05 — coordinate half-turn rank

**Source:** current working paper 0.1c, line 148. **Status:** Lean checked as `PUB05/COORDINATE-HALF-TURN-RANK`.

[[PUB05 - Proof Package|Numbered results]] · [[PUB05 - Supporting claims and evidence|Supporting claims]] · [[PUB05 - Unnumbered assertions inventory|Source-line map]]

## The four preparations

The paper's concrete endpoint uses the identity followed by rotations through $\pi$ about the $x$, $y$ and $z$ axes. Lean evaluates their **actual Rodrigues rotation matrices**:

$$
R_x=\operatorname{diag}(1,-1,-1),\quad
R_y=\operatorname{diag}(-1,1,-1),\quad
R_z=\operatorname{diag}(-1,-1,1).
$$

These are half-turns, separate from the positive quarter-turn construction that reaches full rank fifteen.

## Why the rank is twelve

The observation map takes all fifteen real Bloch coordinates to the two marginal vectors and the oriented correlation vector for each preparation. Lean proves that its kernel for these four settings is **exactly**

$$
(a,b,T)=(0,0,\operatorname{diag}(d_x,d_y,d_z)),
\qquad (d_x,d_y,d_z)\in\mathbb R^3.
$$

Every such diagonal perturbation is invisible because a diagonal half-turn times a diagonal correlation matrix is still diagonal. Conversely, the identity, $x$ half-turn and $y$ half-turn records force every off-diagonal entry to zero. The $z$ half-turn contributes no additional independent constraint. The kernel therefore has dimension three, so rank-nullity gives $15-3=12$.

The existing prepared-history equivalence is specialized to these exact settings: equal finite records mean equal **full exchange histories** at every phase under the paper's model. Thus the twelve dimensions refer to the stated measurement contract, rather than only a sampled-time matrix.

**Lean source:** `Continuance/SpinReadout/HalfTurnRank.lean` · **Verified claim record:** `PUB05/COORDINATE-HALF-TURN-RANK` in `claim-registry.json` · **Full proof receipt:** `verification/current-proof-receipt.json`.
