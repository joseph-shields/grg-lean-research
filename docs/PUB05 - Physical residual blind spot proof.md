# PUB05 — physical disturbances invisible to the residual

**Status: Lean checked.** Distinct physical states can produce different measurement means and identical consistency residuals. This holds in a proved neighborhood of the maximally mixed state and locally around every interior physical state.

[[PUB05 - Proof Package|Paper index]] · [[PUB05 - Linear consistency and residual covariance proof|Residual construction]] · [[PUB05 - Supporting claims and evidence|Supporting evidence map]].

## Source statement and definitions

The supporting statement appears at `sources/PUB05/source/paper.tex`, line 352, and supplement line 66. The original source files remain unchanged.

Write $v\in\mathbb R^{15}$ for the source Bloch coordinates. The decoder $\rho(v)$ is Hermitian and has trace one for every real $v$. Its physical coordinate set is

$$
K=\{v:\rho(v)\succeq0\}.
$$

The source eighteen-mean matrix is $\widetilde M$. Its three-row residual matrix $C$ satisfies $C\widetilde M=0$. The checked physical readout equals $\widetilde Mv$ for every $v\in K$.

## An explicit physical neighborhood

The previously checked Pauli construction proves positivity whenever $|15v_j|\leq1$ for all fifteen coordinates. Since

$$
|v_j|\leq\|v\|_2,
$$

the Euclidean ball

$$
B(0,1/15)\subseteq K
$$

is physical. The zero coordinate state is the maximally mixed matrix $I/4$. Thus it is an interior point of $K$. The radius is a sufficient bound; optimality of that radius is not claimed.

Lean proves the ball inclusion from the positivity theorem and the Euclidean coordinate norm bound. No perturbation-positivity assumption is used at this point.

## Every interior state admits small perturbations

For any $v\in\operatorname{int}K$, the definition of interior in a metric space gives an $\epsilon>0$ with $B(v,\epsilon)\subseteq K$. Consequently,

$$
\|d\|_2<\epsilon\quad\Longrightarrow\quad v+d\in K.
$$

Both decoded matrices then have trace one and are positive. If $d\ne0$, they are distinct because the Pauli decoder is injective. This is a neighborhood in all fifteen coordinate directions.

## Different data, identical residual

The actual physical mean vectors satisfy

$$
z(v+d)=z(v)+\widetilde M d.
$$

The extended measurement map is injective, so these mean vectors differ when $d\ne0$. Nevertheless,

$$
Cz(v+d)=Cz(v)+C\widetilde M d=Cz(v).
$$

The assembled theorem proves positivity, trace one, distinct matrices, distinct physical mean vectors, the exact mean shift and equality of residuals together. At $v=0$, every nonzero $d$ with $\|d\|_2<1/15$ gives such a pair.

## Diagnostic scope

The three residuals detect departure from the specified measurement column space. They cannot identify every error that changes data within that space. The eighteen measured means still distinguish the two physical states in the theorem.

This is an exact statement within the source ideal measurement model. Effective operators for finite pulses or residual coupling require their own calibrated or computed model; this theorem does not supply that physical validation.

## Formal evidence

The proof is `Continuance/SpinReadout/PhysicalResidualBlindSpot.lean`. Its main declaration is `source_physical_residual_interior_theorem`. The explicit origin neighborhood is `source_physical_coordinate_ball`, and `source_physical_invisible_perturbation` binds the coordinate argument to actual physical measurements.

`claim-registry.json` records the source correspondence as `PUB05/PHYSICAL-RESIDUAL-BLIND-SPOT`. The standard full verifier audits all public declarations and their transitive axiom dependencies.
