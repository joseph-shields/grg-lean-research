# PUB07 — parameter preserving alternative normalization

**Source:** Section 5, “An alternative that removes the obstruction,” including the displayed normalization, bridge-curvature ratio and exact illustrative values. The checked Lean file is `Continuance/ReciprocalRadiation/AlternativeNormalization.lean`.

**Status:** Lean checks the coefficient map and scalar-curvature algebra in the source's homogeneous reciprocal ansatz. The [[PUB07 - Local signed continuation proof|local signed ODE continuation]] is checked separately; general metric-level curvature derivation remains open.

For $m,\Lambda>0$, choose the positive representatives

$$
c_1=\sqrt{\sqrt{\Lambda/m}},\qquad b=\sqrt{m/\Lambda}.
$$

Lean proves $c_1^4=\Lambda/m$, $b^2=m/\Lambda$, $c_1^2b=1$ and $b>0$. Substituting this $b$ into the previously checked reciprocal coefficient map gives

$$
m_+=b^2\Lambda=m,\qquad \Lambda_+=m/b^2=\Lambda.
$$

The source's stipulated bridge scalar-curvature formula is $R[g]=6k/b$. For $k>0$, Lean proves

$$
\frac{R[g]}{4\Lambda}=\frac1{\sqrt r},
\qquad r=\frac{4m\Lambda}{9k^2}.
$$

When $m\Lambda>9k^2/4$, $r>1$ and therefore $R[g]<4\Lambda$. This makes the distinction from the equal-curvature prescription explicit. The exact source example $k=1$, $\Lambda=3$, $m=3$ is checked as $r=4$, $b=1$, $R[g]=6$, and the stipulated old physical scalar curvature $4\Lambda=12$.

The checked supercritical [[PUB07 - Endpoint criterion proof|endpoint history]] has positive branch solutions under the strict threshold. This page proves that the alternative normalization preserves its **coefficients** and changes the bridge curvature. The local scalar continuation is in its own proof page; correspondence with a specified global old history and any generic cosmological crossover remain open.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
