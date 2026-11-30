# PUB03 — local Lorentzian realization

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 6.2 — Local realization of the reconstructed operator|Proposition 6.2]].
**Formal status:** Lean checked for the metric, central geodesic, proper time, parallel spatial frame and tidal component in the manuscript's curvature convention.

## What is being realized

Let $T(t)$ be a smooth, symmetric $d\times d$ matrix. With time coordinate $t$ and spatial coordinate $x$, the manuscript uses

$$g=-N(t,x)\,dt^2+\sum_i (dx^i)^2,\qquad N(t,x)=1+x^T T(t)x.$$

This is a **local spacetime metric** wherever $N>0$. Lean proves $N(t,0)=1$ and, from continuity of $T$ at a chosen time, a neighborhood of $(t,0)$ on which $N>0$. Its explicit quadratic-form identity is $-N v_0^2+\sum_i v_i^2$, so the displayed matrix has one timelike and $d$ spatial coordinate directions there. The inverse matrix is checked by multiplication for every point with $N\ne0$.

## Why the central line is freely falling

On $x=0$, every first coordinate derivative of $g$ is zero. The Christoffel symbols computed from the metric and its inverse therefore vanish there. The central curve $t\mapsto(t,0)$ has velocity $(1,0,\ldots,0)$ and zero acceleration, so Lean checks its coordinate geodesic equation directly.

The metric applied twice to this velocity is $-1$. With increasing $t$ as the future direction, this gives proper time $t$, up to the usual additive origin. Each spatial coordinate basis vector is constant, and its connection term vanishes on the line; Lean checks the parallel-transport equation component by component.

## Why its tidal operator is exactly $T$

Spatial differentiation of the **actual quadratic lapse** gives

$$\partial_i N=\sum_j(T_{ij}+T_{ji})x^j
              =2\sum_jT_{ij}x^j.$$

The second equality uses symmetry. Substituting into the coordinate Christoffel formula derived from $g^{-1}$ yields $\Gamma^i{}_{00}=\tfrac12\partial_iN=(Tx)^i$ throughout the positive-lapse region. The mixed coefficient $\Gamma^i{}_{j0}$ vanishes identically.

Lean defines the paper's curvature sign explicitly:

$$R^a{}_{bcd}
=\partial_c\Gamma^a{}_{db}-\partial_d\Gamma^a{}_{cb}
 +\Gamma^a{}_{ce}\Gamma^e{}_{db}
 -\Gamma^a{}_{de}\Gamma^e{}_{cb}.$$

At $x=0$, the connection products vanish. Spatial differentiation of $\Gamma^i{}_{00}=\sum_kT_{ik}x^k$ gives $T_{ij}$; the time derivative of $\Gamma^i{}_{j0}=0$ is zero. Hence $R^i{}_{0j0}=T_{ij}$, with the stated sign.

## Source-to-Lean map

| Manuscript clause | Checked Lean declarations |
| --- | --- |
| Metric, positive lapse and inverse | \`localMetric\`, \`local_metric_diagonal_quadratic\`, \`local_metric_lapse_positive_near_central\`, \`local_metric_inverse_mul\` |
| First derivatives and connection | \`local_metric_partial_central_zero\`, \`local_christoffel_central_zero\`, \`local_christoffel_spatial_time_time_eq_tidal_action\` |
| Central geodesic and proper time | \`central_line_geodesic_equation\`, \`central_line_unit_timelike\` |
| Parallel spatial frame | \`central_spatial_frame_parallel_equation\` |
| Curvature sign and tidal equality | \`localRiemann\`, \`local_riemann_tidal_central\` |

All definitions and proofs are in \`Continuance/TidalReconstruction/LocalMetric.lean\`; the current full build and transitive axiom audit are recorded in \`verification/current-proof-receipt.json\`.

The positivity proof gives a neighborhood at every central point. Their union is a neighborhood of the central line over any compact time interval; the Lean statement does not assert a single uniform spatial radius. This proposition does not prescribe Einstein field equations, matter content or a physical observation. Independent mathematical review, physical validation and full-page Obsidian viewing remain open.

[[PUB03 - Proof Package|PUB03 package]] · [[PUB03 - Working PDF and build evidence|Working PDFs]] · [[Proof standard|Evidence labels]]
