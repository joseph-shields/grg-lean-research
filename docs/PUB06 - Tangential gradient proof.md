# PUB06 — tangential gradient of the quadrupole form

**Source:** current working PUB06 paper, line 35. **Status:** the tangential-gradient clause is Lean checked as `PUB06/TANGENTIAL-GRADIENT`.

[[PUB06 - Proof Package|Numbered results]] · [[PUB06 - Normalized secular channels proof|Actual plane readout]] · [[PUB06 - Unnumbered assertions inventory|Source-line map]]

## Exact directional statement

Let $Q$ be a real symmetric source tensor, $n$ a unit normal, and $v$ any tangent direction with $n\cdot v=0$. Define the quadratic form $q(n)=n^TQn$ and the paper's normalized plane reading $y_n=(I-nn^T)Qn$. Lean proves

$$
\lim_{t\to0,\,t\ne0}\frac{q(n+tv)-q(n)}{t}
=2v\cdot y_n.
$$

Since this equality holds for every tangent $v$, $y_n$ is half the tangential gradient of $q$ at the unit normal. The proof expands the quadratic exactly, uses symmetry to combine the two cross terms, and checks that the remaining term is $tq(v)$ after division by $t$. It then takes the punctured limit. `Continuance/OrbitalQuadrupole/TangentialGradient.lean` uses the same `planeReadout` as Proposition 2.1.

## Degree-four norm products

The adjacent source clause is now checked as `PUB06/QUARTIC-NORM-PRODUCT`. For any two tensors $Q,R$ and every unit normal $n$, Lean constructs a polynomial $P_{Q,R}(n)$ of total degree at most four with

$$
y_Q(n)\cdot y_R(n)=P_{Q,R}(n)
=(Qn)\cdot(Rn)-(n^TQn)(n^TRn).
$$

The last equality uses $n\cdot n=1$. Each $Qn$ component is linear and each quadratic form is degree at most two, so the polynomial has degree at most four. Taking $R=Q$ gives the squared norm of the actual plane-turn reading. `Continuance/OrbitalQuadrupole/QuarticNormProduct.lean` checks the polynomial construction, total-degree bound, evaluation identity, unit-sphere pairing and squared-norm specialization. The bound concerns polynomial functions restricted to unit normals; the raw Cartesian expression for $y_Q(n)\cdot y_R(n)$ away from the sphere need not have degree four. Spherical-design provenance and observational channel separation remain separate.
