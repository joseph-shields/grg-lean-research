# PUB07 — local signed inverse-scale continuation

**Source:** Section 5, the displayed inverse-scale ODE and its next-side interpretation. The exact Lean statements are in `Continuance/ReciprocalRadiation/SignedLocalContinuation.lean`.

**Status:** Lean checks existence and local uniqueness for the homogeneous signed scalar ODE through the crossover, the signs and equations of the local physical scale factors, and the next-side proper-time differential. The later [[PUB07 - Global old and local signed correspondence proof|correspondence proof]] identifies this local branch with the specified explicit supercritical old history.

Define

$$
P(s)=\frac\Lambda3-ks^2+\frac m3s^4,
\qquad s'=-\sqrt{P(s)}.
$$

For $\Lambda>0$, $P(0)=\Lambda/3>0$. Lean proves the vector field $-\sqrt{P(s)}$ is smooth at zero. The Picard–Lindelöf theorem in Mathlib supplies a solution $s(\eta)$ on some open interval $(-\varepsilon,\varepsilon)$ with $s(0)=0$. Lean proves $s'(0)=-\sqrt{\Lambda/3}<0$, and, after shrinking the interval, $P(s(\eta))>0$ throughout it. Thus $s(\eta)>0$ for $\eta<0$ and $s(\eta)<0$ for $\eta>0$. A separate Lean theorem proves that any two local solutions of this same scalar ODE with $s(0)=0$ agree on a neighborhood of zero.

On the old side $\eta<0$, set $a_-=1/s>0$. Lean differentiates this actual radius and checks

$$
a_-'=\frac{\sqrt{P(s)}}{s^2}>0,
\qquad (a_-')^2=\frac m3-ka_-^2+\frac\Lambda3a_-^4.
$$

For $m,\Lambda>0$, take the positive [[PUB07 - Alternative normalization proof|alternative bridge scale]] $b=\sqrt{m/\Lambda}$. On $\eta>0$, set $a_+=-bs>0$. Lean proves

$$
a_+'=b\sqrt{P(s)}>0,
\qquad (a_+')^2=\frac m3-ka_+^2+\frac\Lambda3a_+^4.
$$

The second equation uses the exact reciprocal coefficient map and $b^2=m/\Lambda$. Define the next proper time by $t_+(\eta)-t_+(0)=\int_0^\eta a_+(\xi)\,d\xi$. Lean proves $t_+(0)=0$ and $dt_+/d\eta=a_+>0$ for $0<\eta<\varepsilon$. This fixes the physical time orientation on the next side.

These are **local homogeneous** statements. This module alone does not identify the solution with a specified global old expanding history; the later [[PUB07 - Global old and local signed correspondence proof|backward uniqueness proof]] does. No metric-level crossover or quantum-state inference follows. The separate [[PUB07 - Endpoint criterion proof|endpoint theorem]] establishes the full radiation history above threshold.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
