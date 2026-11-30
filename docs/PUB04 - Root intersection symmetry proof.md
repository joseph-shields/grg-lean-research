# PUB04 — root intersection and projector bridge

**Status:** Lean-checked finite graph bridge for [[PUB04 - Class preparation and exact inverse proof|Proposition 4.1]] and [[PUB04 - Spectral preservation under finite pinning proof|Proposition 6.1]].

## The finite table

For roots $i,j$, let $s=s(i,j)$ be their relation class. Among the 56 graph neighbours $k$ of $i$, count how many have relation class $t$ to $j$. The proposed count depends only on $s$:

| $s\backslash t$ | 2 | 1 | 0 | −1 | −2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2 | 0 | 56 | 0 | 0 | 0 |
| 1 | 1 | 27 | 27 | 1 | 0 |
| 0 | 0 | 12 | 32 | 12 | 0 |
| −1 | 0 | 1 | 27 | 27 | 1 |
| −2 | 0 | 0 | 0 | 56 | 0 |

`tools/pub04_intersection_exact.py` recomputes this with exact integers from the supplied doubled-coordinate CSV. It checks all 57,600 ordered pairs and 3,225,600 neighbour memberships, without a floating-point eigensolver. This is an independent computational cross-check. The same full-pair uniformity is now a Lean theorem, proved by symmetry transport from a bounded root-zero certificate.

## What Lean checks

`RootIntersectionAlgebra.lean` checks all 25 numeric table/eigenvalue equations. `RootIntersectionZeroRow.lean` assembles fifteen bounded kernel certificates for every neighbour count with first root zero and all 240 second roots. Each certificate is regenerated from the supplied doubled-coordinate CSV and checked by Lean's kernel.

`RootReflectionGeneric.lean` proves that an involutive coordinate reflection preserves inner products, relation classes and neighbour-intersection counts. `RootReflectionOne.lean` checks the first reflection; seven generated `RootReflectionGenerator` modules check the remaining coordinate formulas and involutions against the source roots. `RootReflectionOrbit.lean` checks all 239 parent steps of an eight-generator orbit reaching every root from zero. Strong induction on the checked distance transports the root-zero table to **every** ordered root pair. The resulting `root_intersection_regular` has no geometric premise.

`RootProjectorActual.lean` applies the table algebra to the actual root graph. The five printed table matrices are complete, symmetric, pairwise orthogonal and idempotent; the graph Laplacian acts on them at levels $0,28,48,58,60$ and equals their weighted sum. Their checked diagonal traces give multiplicities $1,8,35,112,84$ by the standard finite-dimensional trace–rank identity for idempotents; explicit `Matrix.rank` equalities have not been formalized. This is an exact finite-graph statement. It does not alone establish the positive shifted-resolvent profile required by Proposition 6.1.

## Independent check

`tools/pub04_reflection_exact.py` recomputes all eight reflections, verifies their dot products over all root pairs and checks the orbit in exact Python arithmetic. The Lean modules use source-bound proof-search arrays, but Lean checks their coordinate formulas and every orbit step before using them. The Python receipt is a separate cross-check rather than the proof of the theorem.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
