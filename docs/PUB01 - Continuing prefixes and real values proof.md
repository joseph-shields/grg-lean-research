# PUB01 — continuing prefixes and real values

**Source:** frozen `paper.tex`, lines 469–470. **Status:** the prefix intervals, unique real value, endpoint convention, rational/eventually-periodic equivalence under that convention, and rational finite cyclic words are Lean checked.

## A prefix gives an interval

Fix an integer base $\beta>1$ and an infinite sequence of digits $d_0,d_1,\ldots$, each in $\{0,\ldots,\beta-1\}$. `infinitePrefixWord` reads the first $k$ digits as the integer $w_k$. Lean proves the positional recurrence

$$w_{k+1}=\beta w_k+d_k$$

and the bound $0\leq w_k<\beta^k$. `prefixLower` and `prefixUpper` are the two endpoints $w_k/\beta^k$ and $(w_k+1)/\beta^k$ of the source's half-open prefix interval. `prefix_bounds` proves they lie in $[0,1]$ in the expected order.

## The closures select one real value

`prefixClosed` is the closure $[w_k/\beta^k,(w_k+1)/\beta^k]$. The digit bound in the recurrence makes lower endpoints increase and upper endpoints decrease. `prefixClosed_nested` proves that every next closed interval is contained in the preceding one. `prefix_interval_width` computes its width exactly as $\beta^{-k}$, and `prefix_interval_width_tendsto_zero` proves that width tends to zero.

Each closed interval is nonempty; the first is compact. The nested compact intersection theorem gives a common real value. If two values belonged to every interval, their difference in either direction would be at most $\beta^{-k}$ for every $k$, so both differences are at most zero. `prefixClosed_exists_unique` proves existence and uniqueness with those hypotheses. This is a statement about an arbitrary infinite digit path, with no finite-state assumption.

## Endpoint expansions and the greedy choice

At a boundary $j/\beta$ with $1\leq j<\beta$, there are two paths: digit $j$ followed by zeros, and digit $j-1$ followed by digits $\beta-1$ forever. `zeroTail_prefix_succ` and `maximalTail_prefix_succ` compute every finite prefix of both paths. `zeroTail_value`, `maximalTail_value` and `endpoint_dual_expansions` prove that both closed-interval intersections select $j/\beta$.

`infinitePathValue_shift` proves the first-digit decomposition $x=(d_0+x_{\mathrm{tail}})/\beta$ for **any** infinite digit path. `prepend_value_eq` applies that formula repeatedly: any finite common prefix preserves equal represented values. Thus `endpoint_dual_after_prefix` proves the two expansions after an arbitrary common prefix. These give every interior base-adic endpoint after removing any trailing zero digits from its terminating form.

The half-open intervals state the greedy convention precisely. `prepend_zeroTail_greedy` proves that the terminating path lies in **every** half-open prefix interval. `prepend_maximal_not_halfOpen` proves that the trailing-maximal alternative fails the half-open test at the decisive width. `same_halfOpen_prefix_word` shows two paths whose intervals contain the same real at a given width have the same integer prefix word; `halfOpen_digit_path_unique` then proves that at most one full path for a given real can satisfy the half-open rule at every width. The value 1 is excluded by this fractional half-open convention; the earlier `maximal_word_fraction_is_one` checks its all-maximal alternative representation separately.

## Why eventual repetition gives a rational value

`dropDigits` removes a finite prefix. `pathValue_prefix` proves the exact equation for **every** infinite path:

$$x=\frac{w_t+x_{\rm tail}}{\beta^t}.$$

For a positive period $L$, `periodic_path_fraction` applies the equation with the same path as its tail and solves

$$x=\frac{W_L}{\beta^L-1}.$$

For a transient followed by a repeating tail, `eventual_path_fraction` gives

$$x=\frac{w_t+W_L/(\beta^L-1)}{\beta^t}.$$

`eventual_path_is_rational` supplies an actual rational witness with exactly that value. `finiteCyclicPath` represents **any nonempty** finite indexed digit word by repeating it, and `finite_cyclic_word_rational` and `finite_cyclic_word_is_rational` prove its exact fraction and rationality. The all-maximal word evaluates to 1; it lies outside the greedy fractional half-open convention.

## Why a rational value has an eventual greedy path

Every rational $q$ in $[0,1)$ is a fraction $n/m$ with $0\leq n<m$. `rational_unit_fraction_state` proves this directly from its rational numerator and positive denominator and makes $n$ an actual finite remainder state. `canonicalDigitPath` uses the source's quotient/remainder recurrence to produce a digit at each step. `canonical_prefix_word` identifies every prefix integer with the machine's exact width-$k$ quotient word. The quotient/remainder balance, with the retained remainder strictly below $m$, puts $n/m$ in **every** corresponding half-open prefix interval. `canonical_fraction_value` therefore identifies the selected real with $n/m$. `canonical_path_eventually_periodic` applies finite-state repetition to this actual path.

`rational_has_greedy_eventual_path` constructs the path for each $q\in[0,1)$. If another path represents that same rational and obeys every half-open interval, `halfOpen_digit_path_unique` makes it the canonical path. `greedy_path_rational_iff_eventually_periodic` proves both directions for **any greedy path**. The restriction is exactly the manuscript's endpoint convention: a trailing-maximal alternative at a base-adic boundary is not a greedy path. A fixed finite machine remains its own retained-state trajectory; these results do not replace it with an arbitrary infinite path.

| Printed clause | Current evidence |
| --- | --- |
| Width-$k$ half-open prefix interval and digit bound | `infinitePrefixWord_succ`, `infinitePrefixWord_lt_pow`, `prefix_bounds` — Lean checked |
| Nested closures with vanishing width select one real | `prefixClosed_nested`, `prefix_interval_width_tendsto_zero`, `prefixClosed_exists_unique` — Lean checked |
| Dual interior base-adic endpoints and greedy choice | `endpoint_dual_after_prefix`, `prepend_zeroTail_greedy`, `prepend_maximal_not_halfOpen`, `halfOpen_digit_path_unique` — Lean checked |
| Greedy path represents a rational value exactly when eventually periodic | `greedy_path_rational_iff_eventually_periodic`; arbitrary eventual paths evaluated by `eventual_path_fraction`, canonical rational paths by `rational_has_greedy_eventual_path` — Lean checked |
| Every nonempty finite cyclic word has a rational value | `finite_cyclic_word_rational`, `finite_cyclic_word_is_rational` — Lean checked, including the value-1 endpoint |
| One fixed finite machine follows its retained trajectory | `canonicalDigitPath`, `canonical_path_eventually_periodic` — Lean checked |

**Code:** `Continuance/NumberOcean/PrefixIntervals.lean`, with finite-machine facts in `EventuallyPeriodicSeries.lean`. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Eventually periodic series and endpoint proof|Finite remainder series]] · [[PUB01 - Proof Package|PUB01 result map]]
