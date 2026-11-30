# PUB06 — opening diagonal quadrupole example

**Source:** current working PUB06 paper, lines 25–31. **Status:** Lean checked as `PUB06/OPENING-DIAGONAL-EXAMPLE`.

[[PUB06 - Proof Package|Numbered results]] · [[PUB06 - Plane-turn null space proof|General kernel theorem]] · [[PUB06 - Unnumbered assertions inventory|Source-line map]]

## The printed contrast

For any nonzero real $\epsilon$ with the declared quadrupole units, the source uses

$$Q=\epsilon\,\operatorname{diag}(1,2,-3).$$

Lean checks that this is symmetric, trace free and nonzero. At each of the three coordinate-axis unit normals, the normalized plane-turn vector $(I-nn^T)Qn$ is zero, while the normalized apsidal scalar $n^TQn$ is respectively $\epsilon$, $2\epsilon$ and $-3\epsilon$.

The finite calculation is in `Continuance/OrbitalQuadrupole/OpeningExample.lean`, using the same `planeReadout` and `apsidalReadout` definitions as the numbered readout theorem. It shows exactly how three perpendicular plane turns can hide a nonzero permitted tensor. The source's positive-distribution lemma supplies the separate small-amplitude realization condition; this algebra alone does not establish that a particular observed body has this quadrupole.
