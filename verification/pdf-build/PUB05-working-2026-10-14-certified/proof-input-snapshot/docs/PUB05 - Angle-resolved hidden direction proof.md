# PUB05 — angle-resolved hidden direction

**Result:** [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Lemma 4.1 — An angle-resolved hidden direction|Lemma 4.1]].
**Formal status:** Lean checked against all clauses of the numbered source lemma. The proof uses the explicit Rodrigues rotation for an arbitrary unit axis and checks that it is proper and fixes that axis.

## Coordinate calculation

Write the symmetric correlation change as

$$S=\begin{pmatrix}x&y&u\\y&z&v\\u&v&w\end{pmatrix},\qquad
R_z(\theta)=\begin{pmatrix}\cos\theta&-\sin\theta&0\\
\sin\theta&\cos\theta&0\\0&0&1\end{pmatrix}.$$

The source defines $c(T)=\tfrac12(T_{zy}-T_{yz},T_{xz}-T_{zx},T_{yx}-T_{xy})$. `rotation_z_oriented_components` proves that $c(R_zS)$ is exactly

$$\frac12\bigl(-\sin\theta\,u+(1-\cos\theta)v,\quad
(\cos\theta-1)u-\sin\theta\,v,\quad
\sin\theta(x+z)\bigr).$$

Squaring the components and using $\sin^2\theta+(1-\cos\theta)^2=2(1-\cos\theta)$ gives the Lean theorem `rotation_z_angle_identity`:

$$\|c(R_zS)\|^2=\frac{1-\cos\theta}{2}(u^2+v^2)
+\frac{\sin^2\theta}{4}(x+z)^2.$$

Here $(u,v)$ are the two entries mixing the axis with its perpendicular plane, and $x+z$ is the plane trace. `rotation_axis_z_eq_rotation_z` checks that the general Rodrigues formula reduces to this matrix when $n=e_z$.

## Arbitrary unit axis

For $\|n\|=1$, set $q=Sn$, $m=n^Tq$, $t=\operatorname{tr}S$, $s=\sin\theta$, and $d=1-\cos\theta$. Lean defines the active rotation by Rodrigues' formula

$$R_n(\theta)=\cos\theta\,I_3+d\,nn^T+s[n]_\times,$$

where $[n]_\times q=n\times q$. `rotation_about_orthogonal`, `rotation_about_det_one`, and `rotation_about_fixes_axis` prove $R_n^TR_n=I_3$, $\det R_n=1$, and $R_nn=n$. Thus this is a proper rotation about the stated unit axis in the source's orientation convention.

The direct component identity `rotation_axis_oriented_formula` is

$$c(R_nS)=\frac{s}{2}(tn-q)-\frac{d}{2}(n\times q).$$

The cross product is perpendicular to both $n$ and $q$. With $m=n^Tq$ and $\|n\|=1$,

$$\|n\times q\|^2=\|q-mn\|^2,\qquad
\|tn-q\|^2=(t-m)^2+\|q-mn\|^2.$$

`angle_norm_algebra` checks the full polynomial identity behind these equalities. Substituting $s^2+d^2=2d$ gives `angle_resolved_norm`:

$$\|c(R_nS)\|^2=\frac{1-\cos\theta}{2}\|(I_3-nn^T)Sn\|^2
+\frac{\sin^2\theta}{4}(\operatorname{tr}S-n^TSn)^2.$$

`axis_projection_mulVec` identifies the componentwise perpendicular vector with the displayed matrix expression, and `symmetric_correlation_coordinates` covers **every** symmetric real $3\times3$ matrix, not just a matrix already supplied as six coordinates.

## Which changes stay hidden?

If $\sin\theta\ne0$, both coefficients in the general norm identity are positive. `angle_resolved_hidden_iff` proves $c(R_nS)=0$ exactly when $Sn=(\operatorname{tr}S)n$. The proof uses nonnegativity of squared lengths and checks the reverse implication too.

For a half-turn ($\sin\theta=0$, $\cos\theta=-1$), `angle_resolved_half_turn` proves $c(R_nS)=0$ exactly when $Sn$ is parallel to $n$. For an identity angle ($\sin\theta=0$, $\cos\theta=1$), `angle_resolved_identity` proves every symmetric $S$ stays hidden. These statements cover the endpoint angles without dividing by $\sin\theta$.

## Scope

The proof covers the mathematical statement of Lemma 4.1 for real symmetric $S$, a unit axis, and the explicit proper Rodrigues rotation through any real angle. It does not rely on a numerical sample or an assumed change-of-frame covariance rule. Independent specialist review, the rest of PUB05, physical validation, and a full impersonal-language audit remain separate work. Exact declaration bindings and the current Lean receipt are recorded in `claim-registry.json` and `verification/current-proof-receipt.json`.

[[PUB05 - Proof Package|PUB05 package]] · [[Proof standard|Evidence labels]]
