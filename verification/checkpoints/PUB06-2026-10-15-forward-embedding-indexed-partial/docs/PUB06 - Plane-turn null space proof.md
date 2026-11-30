# PUB06 — plane-turn null space

**Theorem 3.1 is partially formalised.** Lean checks the exact criterion for full recovery and proves the printed expression is an upper bound for the actual tensor-kernel dimension. Equality remains an open proof obligation.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 3.1 — Exact plane-turn null space|Source theorem]] · [[PUB06 - Proof Package|Paper proof map]].

## What the reading measures

Each unit normal $\ell_i$ gives the projection of $Q\ell_i$ perpendicular to $\ell_i$, with $Q$ a symmetric trace-free $3\times3$ matrix. A zero reading says that $\ell_i$ is an eigenvector of $Q$. Lean represents all five independent entries of $Q$ by an explicit linear equivalence, so the ambient tensor space has dimension five.

Connect two sampled normals when their dot product is nonzero. Symmetry of $Q$ forces the eigenvalues at connected normals to agree: taking the dot product of each eigenvector equation with the other normal gives $(\alpha_i-\alpha_j)(\ell_i\cdot\ell_j)=0$. This equality propagates along every graph path. Thus an invisible $Q$ acts as one scalar on each component's span. Lean also proves that distinct component spans are orthogonal.

If the graph is connected and the normals span $\mathbb R^3$, the single scalar action holds everywhere. Trace freedom makes that scalar zero. Hence the complete plane-turn observation map is injective.

Conversely, if the sampled span is proper, choose a nonzero vector $w$ perpendicular to every sampled normal. The trace-free tensor

$$Q_w=ww^T-\frac{w\cdot w}{3}I$$

is nonzero but its action on every sampled normal is parallel to that normal, so every plane reading vanishes. If the graph is disconnected, the orthogonal component spans in three dimensions force one component to span a line. Choose its normal as $w$. Every sampled normal is either parallel or perpendicular to $w$, and the same $Q_w$ is again invisible. These are exact constructions, not numerical rank tests.

The Lean result `plane_observation_injective_iff_connected_full_span` therefore proves, for a nonempty family of unit normals, that full recovery holds exactly when their span is $\mathbb R^3$ and their nonorthogonality graph is connected. It checks the final sentence of the source theorem without using the source's unproved dimension formula.

## Remaining formula

The manuscript states $\dim\ker\mathcal D=c+s(s+1)/2-1$, where $c$ is the number of graph components and $s$ is the dimension of the orthogonal complement of the sampled span. Lean now defines $c$ as the cardinality of the graph-component quotient for a finite sample. It proves that the component spaces are mutually orthogonal, have an internal direct sum, and exhaust the sampled span. Their dimensions add to $r$; adding the orthogonal complement's dimension $s$ gives $r+s=3$. One unit representative from each component is linearly independent, so $1\leq c\leq r\leq3$ for a nonempty sample.

Lean also proves that symmetry eliminates cross terms between the sampled span and its orthogonal complement, so an invisible tensor preserves the unused-direction space. It separately proves that real symmetric $s\times s$ matrices have $s(s+1)/2$ coordinates, one for each unordered index pair. For the **abstract** parameter space consisting of $c$ component scalars and one symmetric complement matrix, the weighted trace map is nonzero because every sampled component has positive dimension. Rank-nullity therefore gives its trace-zero subspace the exact dimension $c+s(s+1)/2-1$.

The operator bridge is now checked as well. Lean identifies a coordinate tensor with its action on Euclidean three-space. It proves that an invisible symmetric tensor preserves the orthogonal complement in those coordinates and acts there as a self-adjoint operator. An orthonormal basis identifies every such operator with a symmetric $s\times s$ matrix, including the $s=0$ case. These facts justify the complement-matrix parameter.

Lean now constructs the **forward linear map** from the actual plane-observation kernel to those block parameters. It takes the scalar eigenvalue on each graph component and the symmetric matrix of the action on the unused directions. Orthogonal direct-sum decomposition proves this map is injective: if every component scalar and the complement matrix vanish, the tensor acts as zero on every block and is therefore zero. A trace decomposition over the same blocks proves that the forward image satisfies the weighted trace-zero equation. Thus the actual kernel embeds in the previously counted trace-zero parameter space, and its dimension is **at most** $c+s(s+1)/2-1$ for a finite nonempty unit-normal family.

The remaining step is **surjectivity**: construct an invisible STF tensor for every trace-zero block parameter tuple, by assembling scalar actions on the component spaces and the prescribed symmetric action on unused directions. Then verify trace freedom, zero plane readings, and that the forward map returns the input tuple. The upper bound alone does not establish the manuscript's equality. Theorem 3.1 remains partial until the reverse map is checked.

## Evidence and scope

`Continuance/OrbitalQuadrupole/PlaneKernel.lean` defines the observation map and proves the criterion and witness lemmas. `verification/current-proof-receipt.json` records the full build and transitive axiom audit for the integrated file. The graph uses exact nonzero dot products; near-zero floating-point values require a separate stability analysis. The proof assumes unit normals and exact readings, as in the mathematical statement.
