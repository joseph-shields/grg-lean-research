# PUB02 — optimal distance runner proof

**Source:** frozen `sources/PUB02/source/paper.tex`, Theorem 5.1 and reference algorithms; supplied `sources/PUB02/code/recovery.py`, `optimal_distance` at lines 190–194. Lean file: `Continuance/ScheduledRecovery/OptimalDistanceRunner.lean`.

## What the typed runner computes

For ordinary inputs $m\ge1$, $q\ge2$ and $\kappa\ge1$, the source factors $q$, finds the first positive recurrence zero modulo each prime, takes the smallest resulting rank $z$, and returns

$$m-\left\lfloor\frac{m+z-1}{z}\right\rfloor.$$

`sourceRankList` follows those steps using the checked [[PUB02 - Trial division implementation proof|trial-division loop]] and a bounded first-zero search over $1,\ldots,p+1$. `bounded_rank_search_eq` proves the search returns the projective sampling rank for every prime input. Thus the zero fallback in `sourcePrimeRank` is unreachable for every factor emitted by the trial loop. `source_rank_list_mem_iff` proves the list contains exactly the ranks at actual prime factors of $q$, and `source_least_rank_eq` proves its minimum is the least rank $z_{\min}$ from the paper. The list is nonempty because $q\ge2$ has a prime factor.

The integer identity $\lceil m/z\rceil=\lfloor(m+z-1)/z\rfloor$ then connects the exact source expression to the checked [[PUB02 - Optimal schedule proof|consecutive-schedule theorem]]. `source_optimal_distance_eq` proves the returned number is the true largest achievable worst-case state separation for **every positive $m$, every $q\ge2$, every natural $\kappa$ and every consecutive start time**. The paper's positive-$\kappa$ inputs are included. The preceding theorem already bounds every other schedule of the same size, so this is an optimum rather than only one schedule's distance.

## Independent source check

`tools/check_pub02_distance_helpers.py` compares the actual Python `optimal_distance` with direct recurrence enumeration of **every nonzero state difference**, using $q=2,\ldots,25$, $\kappa=1,2,3$, $m=1,\ldots,10$ and consecutive starts 0 and 3: **1,440 exact settings**. It also checks **six** invalid parameter controls. The receipt binds the frozen paper, Python source, checker and Lean files by hash. This finite check exercises the supplied runtime; the Lean theorem supplies the unbounded typed mathematical result.

**Scope:** the typed runner and theorem do not prove Python `isinstance` behavior on arbitrary objects, caching, exact exception messages or unrestricted interpreter refinement. The six controls are finite source evidence for ordinary invalid values. Independent specialist review and native Obsidian visual QA remain open.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Evidence map]]
