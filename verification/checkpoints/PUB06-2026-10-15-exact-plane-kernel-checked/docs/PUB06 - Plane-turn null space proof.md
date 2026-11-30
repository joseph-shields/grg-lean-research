# PUB06 — plane-turn null space

**Theorem 3.1 is Lean checked** for a finite nonempty family of unit normals and exact plane-turn readings. Lean proves both the printed kernel-dimension equality and the criterion for full recovery.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 3.1 — Exact plane-turn null space|Source theorem]] · [[PUB06 - Proof Package|Paper proof map]].

## What the reading measures

Each unit normal $\ell_i$ gives the projection of $Q\ell_i$ perpendicular to $\ell_i$, with $Q$ a symmetric trace-free $3\times3$ matrix. A zero reading says that $\ell_i$ is an eigenvector of $Q$. Lean represents all five independent entries of $Q$ by an explicit linear equivalence, so the ambient tensor space has dimension five.

Connect two sampled normals when their dot product is nonzero. Symmetry of $Q$ forces the eigenvalues at connected normals to agree: taking the dot product of each eigenvector equation with the other normal gives $(\alpha_i-\alpha_j)(\ell_i\cdot\ell_j)=0$. This equality propagates along every graph path. Thus an invisible $Q$ acts as one scalar on each component's span. Lean also proves that distinct component spans are orthogonal.

If the graph is connected and the normals span $\mathbb R^3$, the single scalar action holds everywhere. Trace freedom makes that scalar zero. Hence the complete plane-turn observation map is injective.

Conversely, if the sampled span is proper, choose a nonzero vector $w$ perpendicular to every sampled normal. The trace-free tensor

$$Q_w=ww^T-\frac{w\cdot w}{3}I$$

is nonzero but its action on every sampled normal is parallel to that normal, so every plane reading vanishes. If the graph is disconnected, the orthogonal component spans in three dimensions force one component to span a line. Choose its normal as $w$. Every sampled normal is either parallel or perpendicular to $w$, and the same $Q_w$ is again invisible. These are exact constructions, not numerical rank tests.

The Lean result `plane_observation_injective_iff_connected_full_span` therefore proves, for a nonempty family of unit normals, that full recovery holds exactly when their span is $\mathbb R^3$ and their nonorthogonality graph is connected. It checks the final sentence of the source theorem without using the source's unproved dimension formula.

## Exact kernel dimension

The manuscript states $\dim\ker\mathcal D=c+s(s+1)/2-1$, where $c$ is the number of graph components and $s$ is the dimension of the orthogonal complement of the sampled span. Lean now defines $c$ as the cardinality of the graph-component quotient for a finite sample. It proves that the component spaces are mutually orthogonal, have an internal direct sum, and exhaust the sampled span. Their dimensions add to $r$; adding the orthogonal complement's dimension $s$ gives $r+s=3$. One unit representative from each component is linearly independent, so $1\leq c\leq r\leq3$ for a nonempty sample.

Lean also proves that symmetry eliminates cross terms between the sampled span and its orthogonal complement, so an invisible tensor preserves the unused-direction space. It separately proves that real symmetric $s\times s$ matrices have $s(s+1)/2$ coordinates, one for each unordered index pair. For the **abstract** parameter space consisting of $c$ component scalars and one symmetric complement matrix, the weighted trace map is nonzero because every sampled component has positive dimension. Rank-nullity therefore gives its trace-zero subspace the exact dimension $c+s(s+1)/2-1$.

The operator bridge is now checked as well. Lean identifies a coordinate tensor with its action on Euclidean three-space. It proves that an invisible symmetric tensor preserves the orthogonal complement in those coordinates and acts there as a self-adjoint operator. An orthonormal basis identifies every such operator with a symmetric $s\times s$ matrix, including the $s=0$ case. These facts justify the complement-matrix parameter.

Lean constructs the **forward linear map** from the actual plane-observation kernel to those block parameters. It takes the scalar eigenvalue on each graph component and the symmetric matrix of the action on the unused directions. Orthogonal direct-sum decomposition proves this map is injective: if every component scalar and the complement matrix vanish, the tensor acts as zero on every block and is therefore zero. A trace decomposition over the same blocks proves that the forward image satisfies the weighted trace-zero equation.

For the **reverse map**, Lean builds one linear operator on the direct sum of these orthogonal blocks: multiplication by the chosen scalar on each sampled component, and the chosen symmetric operator on the unused directions. It conjugates this block operator onto Euclidean three-space and returns to the original matrix coordinates. Symmetry on each block and orthogonality between blocks make the resulting matrix symmetric. The weighted trace-zero equation makes its trace zero. Every sampled unit normal lies in its graph-component block, so its tensor action is parallel to that normal and its plane-turn reading is zero.

Lean proves that extracting the component scalars and complement matrix from this constructed tensor returns the starting tuple. The forward map is therefore bijective; `planeKernelTraceEquiv` gives an exact linear equivalence between the **actual** plane-observation kernel and the trace-zero parameter space. Combining that equivalence with the previously checked parameter count yields $\dim\ker\mathcal D=c+s(s+1)/2-1$ in `plane_kernel_finrank_eq_printed_formula`. The sampled rank and complement rank satisfy $r+s=3$, so this is the source theorem's $s=3-r$. Along with the earlier injectivity criterion, this checks both parts of Theorem 3.1.

## Evidence and scope

`Continuance/OrbitalQuadrupole/PlaneKernel.lean` defines the observation map and proves the criterion, explicit witnesses and exact kernel dimension. `verification/current-proof-receipt.json` records the full build and transitive axiom audit for the integrated file. The graph uses exact nonzero dot products; near-zero floating-point values require a separate stability analysis. The proof assumes a finite nonempty family of unit normals and exact readings, as in the mathematical statement.
