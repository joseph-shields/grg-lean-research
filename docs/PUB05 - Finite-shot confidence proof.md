# PUB05 — finite-shot confidence and projected radius

**Status: Lean checked for the ideal independent binary-shot model.** This unnumbered result covers the source maximum-mean confidence event and its projected trace-distance radius for every positive integer shot count and every $0<\delta<1$.

## Source and sampling model

The frozen statement is `sources/PUB05/source/paper.tex`, lines 298–303; the supplement supplies the bounded-outcome derivation. Each of the fifteen configurations uses the same positive integer count $N$. Trials are independent within and across configurations, controls are ideal, and each trial begins with the same physical density matrix.

The physical mean $y_i$ lies in $[-1,1]$, as proved from the actual source unitary histories. A shot has values $\pm1$ with probabilities $(1+y_i)/2$ and $(1-y_i)/2$.

Lean constructs a genuine probability mass function with precisely these binary probabilities. Its joint mass is the previously checked product mass. The measure is proved equal to the product of the one-shot measures, and its integrals equal the finite expectations used in [[PUB05 - Minimax allocation proof|the covariance proof]]. Thus the concentration result applies to that same shot experiment.

## Exponential bound for one shot

A centered binary shot $X-y$ has mean zero and range width two. Lean applies Mathlib's proved bounded-variable Hoeffding lemma to this actual variable, giving

$$
\mathbb E e^{t(X-y)}\leq e^{t^2/2}\qquad(t\in\mathbb R).
$$

The variable's mean and independence are derived from the constructed probability law. The exponential bound is proved by the library and instantiated with the checked binary range.

## Sample-mean tails

The $N$ centered shots in any one configuration are independent, so their sum has exponential bound $e^{Nt^2/2}$. Mathlib's proved Chernoff bound gives, for $\epsilon\geq0$,

$$
\Pr(\widehat y_i-y_i\geq\epsilon)
\leq e^{-N\epsilon^2/2}.
$$

Applying the same argument to the negative centered sum gives the lower tail. Lean checks the sum-to-average conversion using $N>0$ and obtains

$$
\Pr(|\widehat y_i-y_i|\geq\epsilon)
\leq2e^{-N\epsilon^2/2}.
$$

The finite union bound over the fifteen configurations therefore gives

$$
\Pr(\exists i:\ |\widehat y_i-y_i|\geq\epsilon)
\leq30e^{-N\epsilon^2/2}.
$$

## The source confidence event

For $0<\delta<1$, define

$$
\epsilon_N=\sqrt{\frac{2\log(30/\delta)}{N}}.
$$

Lean proves this is positive and that the failure-bound expression at $\epsilon_N$ equals $\delta$ exactly. The complement of the closed simultaneous event is contained in the event bounded above, so

$$
\Pr\left(\max_i|\widehat y_i-y_i|\leq\epsilon_N\right)\geq1-\delta.
$$

The finite maximum is defined in Lean and proved equivalent to the coordinatewise event. The kernel-checked theorem applies to every admissible state and positive integer shot count.

## Projected trace-distance radius

The raw estimate is $\widehat v=K\widehat y$, with the actual source inverse $K$. On the simultaneous event, the Euclidean error in the fifteen means is at most $\sqrt{15}\epsilon_N$. The checked inverse bound gives

$$
\|\widehat v-v\|_2\leq\frac{\sqrt{15}\epsilon_N}{s_*},
$$

where $s_*$ is the exact least singular value of the source measurement operator.

The estimator projects this raw vector onto the physical coordinate set in the Frobenius metric. The chosen projection is a function of the raw data alone. Lean proves it is nearest and has the Frobenius target guarantee for every physical target. The Pauli norm conversion and the physical trace-distance cap then give

$$
D(\widehat\rho_{\mathrm{proj}},\rho)
\leq\min\left(1,\frac{\sqrt{15}\epsilon_N}{2s_*}\right).
$$

Every outcome in the simultaneous mean event satisfies this projected bound. Monotonicity of probability transfers the same lower probability $1-\delta$ to the projected confidence event.

## Scope and proof files

The result is conditional on the stated independent-shot and ideal-control experiment. It certifies the mathematical Frobenius metric projection. Refinement of the source eigenvalue/simplex implementation is a separate registered obligation in [[PUB05 - Supporting claims and evidence|the supporting map]]. Empirical coverage and nonideal measurement models require their own evidence.

The Lean sources are `Continuance/SpinReadout/ShotProbability.lean`, `Confidence.lean` and `ConfidenceProjection.lean`. The assembled declaration is `source_physical_confidence_theorem`. `joint_shot_integral_eq_expectation` binds the measures to the existing expectations; `source_mean_simultaneous_confidence` and `source_projected_trace_confidence` state the two probability guarantees.
