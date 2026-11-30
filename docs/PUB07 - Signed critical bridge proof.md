# PUB07 — signed critical reciprocal bridge

**Source:** Section 4.1, “Both critical expanding branches,” of the tracked PUB07 working paper. The exact checked statements are in `Continuance/ReciprocalRadiation/CriticalReciprocalBridge.lean`.

**Status:** Lean checked for the displayed critical `tanh` field, its value and derivative at the crossover, each positive physical branch on its own conformal domain, the proper-time differentials, and the two source squared-radius formulas. This is a local branch exchange. It does not turn either critical branch into a full bang-to-future-infinity history.

## Coordinates and domains

Write $H=\sqrt{\Lambda/3}>0$, $E=3k/(2\Lambda)>0$ and $\alpha=H\sqrt E$. The conformal coordinate is $\eta$, with the crossover at $\eta=0$. The old physical history uses $\eta<0$; the next physical history uses $\eta>0$. Their proper times are different functions of $\eta$.

The signed field is

$$
s(\eta)=-\frac{\tanh(\alpha\eta)}{\sqrt E}.
$$

Lean proves $s(0)=0$ and, for every real $\eta$,

$$
\frac{ds}{d\eta}=-H(1-Es^2),\qquad s'(0)=-H.
$$

Thus the signed field has a finite first derivative at the crossover. The formula itself is defined for every real $\eta$; the checked derivative is the precise regularity claim made here.

## Old side: the upper branch

For $\eta<0$, $s(\eta)>0$ and the physical old radius $a_-=1/s$ is positive. With one old proper-time origin chosen as

$$
t_-(\eta)=-H^{-1}\log[-\sinh(\alpha\eta)],
$$

Lean proves $dt_-/d\eta=a_-$ and eliminates $\eta$ to give

$$
a_-^2=E+E e^{2Ht_-}.
$$

This is exactly the printed upper critical family at $C=E$. Its printed arbitrary positive $C$ is already checked separately in [[PUB07 - Supporting claims and evidence|the branch proof]]; the current bridge declaration binds the particular time origin above. A different old proper-time origin changes the coefficient.

## Next side: the lower branch

For $\eta>0$, the physical next radius and elapsed proper time are

$$
a_+=-Es=\sqrt E\tanh(\alpha\eta)>0,
\qquad
t_+-t_B=H^{-1}\log\cosh(\alpha\eta)>0.
$$

Lean proves $dt_+/d\eta=a_+$ and eliminates $\eta$ to give

$$
a_+^2=E\left(1-e^{-2H(t_+-t_B)}\right),
$$

exactly the printed lower critical formula at arbitrary bang time $t_B$. The separate branch theorem checks its physical Friedmann equations and divergent remaining conformal duration.

On the **old** domain, Lean also proves the algebraic signed identity $(1/s)(-Es)=-E$. Here $-Es$ is the continuation of the next-side formula; it is negative on $\eta<0$ and is not a second physical scale factor there. The two positive physical histories occupy opposite sides of the crossover.

## Scope

The proof binds the source formulas using $H=\sqrt{\Lambda/3}$ and $E=3k/(2\Lambda)$ with $k,\Lambda>0$. The critical fixed-point relation $m\Lambda=9k^2/4$ is supplied by the separate critical-branch package when applying the physical radiation equations. This local exchange does not prove uniqueness of every possible critical solution, a metric-level smooth extension, or a further future-infinity endpoint for the new history.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
