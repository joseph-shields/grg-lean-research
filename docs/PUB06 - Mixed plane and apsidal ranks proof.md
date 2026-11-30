# PUB06 — mixed plane and apsidal readings

**Source:** current working PUB06 paper, line 154. **Status:** Lean checked as `PUB06/MIXED-CHANNEL-RANKS`.

[[PUB06 - Proof Package|Numbered results]] · [[PUB06 - Plane-turn null space proof|Plane-turn kernel]] · [[PUB06 - Two full orbital readings proof|Full-vector inverse]] · [[PUB06 - Unnumbered assertions inventory|Source-line map]]

## One scalar for a nonorthogonal pair

Take two **independent, nonorthogonal** normals. A symmetric tensor invisible to both plane turns has each normal as an eigenvector. Symmetry makes their eigenvalues equal because the normals have nonzero dot product. If one apsidal scalar is zero, both eigenvalues are zero; the tensor annihilates both normals. The checked two-full-vector uniqueness theorem then makes the STF tensor zero. `nonorthogonal_two_planes_one_apsidal_complete` proves this using the actual plane and apsidal readouts. The general [[PUB06 - Plane-turn null space proof|kernel theorem]] establishes that the two plane turns alone leave one dimension.

## Two scalars for a perpendicular pair

For perpendicular unit normals $n,m$, Lean constructs the explicit symmetric trace-free tensor

$$Q=nn^T+2mm^T-I.$$

It has $Qn=0$ and $Qm=m$. Both plane turns vanish; the apsidal reading at $n$ is zero, while the reading at $m$ is one. Thus one scalar leaves a real diagonal ambiguity. `perpendicular_two_planes_one_apsidal_ambiguous` checks the tensor and every reading.

With both apsidal readings zero, the full vectors at $n$ and $m$ are zero. Perpendicular unit normals are independent, so the checked two-vector inverse makes the tensor zero. `perpendicular_two_planes_two_apsidal_complete` proves this step. The result concerns exact separated normalized channels; calibration and observed orbital data are separate.
