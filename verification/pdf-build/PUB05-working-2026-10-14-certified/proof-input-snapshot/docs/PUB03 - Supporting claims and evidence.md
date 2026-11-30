# PUB03 — supporting claims and evidence

This working map tracks mathematical claims outside the eleven numbered results. Its inventory is still being expanded; completing the numbered results alone does not complete the paper.

## Whitened tidal representation

**Source:** The paragraph immediately following Proposition 4.1 in `sources/PUB03/source/paper.tex`.
**Formal status:** Lean checked under the stated positive-Gram, compatible-motion model. This is an unnumbered supporting claim; numbered coverage remains 20/66.

The source states that

$$C_W=G^{-1/2}B_WG^{-1/2}$$

is orthogonally similar to $T$, with orthogonal factor $Q=XG^{-1/2}$.

## Checked proof

1. For positive-definite $G$, define $S$ as the canonical positive square root of $G^{-1}$. Lean checks that $S$ is positive and symmetric, $S^2=G^{-1}$, $SGS=I$, and $S=(\sqrt G)^{-1}$. Thus $S$ is the manuscript's positive inverse square root.
2. Set $Q=XS$. The actual Gram identity $X^TX=G$ gives $Q^TQ=S X^TX S=SGS=I$. Since $Q$ is square, $QQ^T=I$ too.
3. [[PUB03 - Material tide and spectrum proof|Proposition 4.1]] supplies the actual identity $B_W=X^TTX$. Hence $C_W=SB_WS=Q^TTQ$. This proves symmetry and exact equality of characteristic polynomials, so the ordinary eigenvalues agree with multiplicity.

The source-level declaration `compatible_motion_whitened_tide` derives these identities for every time of an admitted compatible $C^2$ motion. Its helpers are `positiveGramInverseSqrt`, `positive_gram_inverse_sqrt_data`, `whitened_gram_factor_orthogonal`, and `whitened_material_tide_representation` in `Continuance/TidalReconstruction/Whitening.lean`. The registry binds the exact source paragraph and all five declarations to the transitive axiom audit in `verification/current-proof-receipt.json`. The manuscript's final sentence about implementation choices is numerical guidance; no numerical-performance claim follows from the algebraic theorem.

Supplied numerical checks remain computational evidence with their recorded domains. They do not replace the general finite-dimensional proof.

## Inventory and review

Further unnumbered derivations, examples, implementation statements and scope claims must be bound to their source locations and evidence before the paper is complete. Independent specialist review and physical measurement validation remain open.

[[PUB03 - Proof Package|Numbered result map]] · [[Proof standard|Evidence labels]] · [[00 - Proof Packages|All packages]]
