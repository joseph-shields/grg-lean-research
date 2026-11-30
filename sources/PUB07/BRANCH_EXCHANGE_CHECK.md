# Critical reciprocal branch exchange

**Version:** companion to the focused paper 1.4.  
**Status:** exact calculation in the specified homogeneous radiation model; not a generic CCC matching theorem.

## The object being carried

Two physical radiation histories share a common conformal coordinate, but have distinct proper times. Let the old history's scale factor be `a_-`, the new one's `a_+`, and their proper times `t_-`, `t_+`. The old side is `eta < 0`; the crossover is `eta = 0`; the new side is `eta > 0`. The common bridge is regular; the new physical metric still has its Big-Bang singularity.

Set
\[
H=\sqrt{\Lambda/3},\quad x_E=3k/(2\Lambda),\quad b=x_E,\quad
m=9k^2/(4\Lambda),\quad \alpha=H\sqrt{x_E}.
\]
The equality `b = x_E` already follows from equal bridge curvature, independently of `m`. The fixed-point condition makes the minimum of the Friedmann polynomial a double root. In squared radii, the reciprocal map is `x_+ = x_E^2/x_-` on an identified inversion domain.

## One signed field joins the two physical domains

On the old upper branch let `s = 1/a_-`. Its smooth signed extension is
\[
s(\eta)=-x_E^{-1/2}\tanh(\alpha\eta).
\]
It obeys
\[
s'=-H(1-x_Es^2),\qquad
(s')^2=\Lambda/3-ks^2+ms^4/3.
\]
At the crossover `s(0) = 0` and `s'(0) = -H`, so the zero is simple.

For `eta < 0`,
\[
a_-=-\sqrt{x_E}\coth(\alpha\eta),\qquad
 t_--t_0=-H^{-1}\ln[-\sinh(\alpha\eta)].
\]
The derivative is `dt_-/deta = a_- > 0`. Eliminating `eta` gives
\[
a_-^2=x_E+x_Ee^{2H(t_--t_0)},
\]
which is the entire upper expanding family, with arbitrary positive exponential coefficient supplied by `t_0`. The radius tends to the static value as `t_- -> -infinity`, and to infinity as `eta -> 0-`.

For `eta > 0`, define
\[
a_+=-bs=\sqrt{x_E}\tanh(\alpha\eta),\qquad
 t_+-t_B=H^{-1}\ln\cosh(\alpha\eta).
\]
Then `dt_+/deta = a_+ > 0` and
\[
a_+^2=x_E\left[1-e^{-2H(t_+-t_B)}\right].
\]
This is exactly the lower Big-Bang branch. The new proper time starts at `t_B`, while the new radius approaches the static value as `eta -> +infinity`.

## What is proved and what is not

The common conformal field joins the old **future-infinity endpoint** to the new **Big-Bang endpoint**. That local reciprocal matching works. The old history has no Big Bang; the new history has no further future-infinity endpoint. Hence the local pair does not provide two full bang-to-future-infinity histories or an indefinitely repeatable chain under these exact assumptions.

The formula is not a finite-proper-time crossing through the static radius. It does not identify old and new physical proper times or treat both aeons as the same physical domain. Both Friedmann equations and the time relations are checked in `verification_checks.py`.

## Friedrich's distinct reciprocal continuation

In his normalized inverse-scale variables,
\[
(\Omega')^2=\lambda/3-R[h]\Omega^2/6+\rho_*\Omega^4/3.
\]
With `omega = -1/Omega`,
\[
(\omega')^2=\rho_*/3-R[h]\omega^2/6+\lambda\omega^4/3.
\]
This is Friedrich's Eq. (1.7), with the roles of `lambda` and `rho_*` interchanged. In the supercritical case the quartic is positive; at the new zero its value is `rho_*/3 > 0`. It supplies a pre-existing homogeneous reciprocal extension, not a proof of preserved dimensionful constants or of the equal-curvature prescription.
