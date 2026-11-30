# PUB03 — opposite rotations, one tidal spectrum

**Source:** current PUB03 `paper.tex`, line 238, after Proposition 6.1. **Status:** the opposite-rotation and conditional angular-speed clauses are Lean checked as `PUB03/REVERSED-ROTATION` and `PUB03/ANGULAR-SPEED-CONDITION`.

[[PUB03 - Proof Package|Numbered results]] · [[PUB03 - Unnumbered assertions inventory|Source-line map]] · [[PUB03 - Equal shapes and tidal focusing proof|Full family derivation]]

The paper's explicit family has

$$
W_\omega=2\omega J,
\qquad
\mathsf T_\omega(t)=\frac{\omega^2}{(1+\alpha t)^4}
\operatorname{diag}(1,1,0),
\qquad
G_\omega(t)=(1+\alpha t)^2I_3.
$$

Replacing $\omega$ by $-\omega$ therefore gives $W_{-\omega}=-W_\omega$ and $\mathsf T_{-\omega}(t)=\mathsf T_\omega(t)$ as **matrix equalities**, stronger than equality of spectra. For $\omega\ne0$, the $(1,2)$ entries of the skew records are respectively $2\omega$ and $-2\omega$, so the records differ. Since the pairing is determined by a motion and its velocity, these cannot be the same carried motion. The common Gram history follows from the source family's checked identity.

`Continuance/TidalReconstruction/SphericalFamily.lean` proves these statements as `spherical_skew_reversed`, `spherical_tide_reversed` and `spherical_skew_reversal_distinct`. This is an exact Jacobi-model construction. It does not claim two observed physical fields were measured or that a finite range experiment distinguishes the motions.

## When the rotation slows

The angular-rate magnitude is $|\dot\theta|=|\omega|/s(t)^2$, where $s(t)=1+\alpha t$. For $\alpha>0$, $\omega\ne0$, $t_1<t_2$ and $s(t_1)>0$, one has $0<s(t_1)<s(t_2)$, hence

$$
\frac{|\omega|}{s(t_2)^2}<\frac{|\omega|}{s(t_1)^2}.
$$

`spherical_angular_speed_decreases` checks this strict inequality for the displayed source family. For $\alpha=0$ the magnitude is constant; for a contracting positive scale it grows as time increases. The current working paper states the expanding, nonzero condition explicitly.
