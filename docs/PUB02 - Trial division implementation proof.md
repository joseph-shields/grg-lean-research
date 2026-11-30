# PUB02 — trial division implementation proof

**Source:** frozen `sources/PUB02/source/paper.tex`, reference-algorithm sentence at line 405; supplied `sources/PUB02/code/recovery.py`, `prime_divisors` at lines 130–142 and its use in `rank_of_apparition`, `state_distance`, `distance_witness` and `optimal_distance`. Formal file: `Continuance/ScheduledRecovery/TrialDivision.lean`.

## The loop and its invariant

The supplied loop tests 2, then 3, 5, 7 and successive odd candidates. When a candidate divides the current remainder, an inner loop divides out **every** copy before moving on. The outer loop stops once the candidate squared exceeds the remainder and appends that remainder if it exceeds one.

`stripPower` models the inner loop with a count certificate. For every positive remainder and candidate at least two, Lean proves

$$
n=d^e r,\qquad r>0,\qquad d\nmid r.
$$

When $d$ is prime, the remaining prime-factor set is exactly the original set with $d$ removed. Every other prime factor is preserved. The outer invariant `factorsAtLeast` states that no prime factor of the current remainder lies below the candidate. This makes a dividing candidate prime. The next-candidate proof shows that skipping even numbers after two cannot skip a prime. When $d^2>r$, the invariant proves the positive remainder is one or prime.

`trialPrimeFactors` follows those source branches with a terminating natural-number measure. Lean proves its emitted list is strictly increasing and its set is exactly `Nat.primeFactors q`. Therefore, for **every ordinary integer $q\ge2$**, `trial_prime_factors_exact` identifies its output with the ascending list of distinct prime divisors. `trial_prime_input_iff` also proves the caller's singleton test returns true exactly for primes in that domain.

## Source comparison and scope

The source-bound independent checker compares the actual Python `prime_divisors` output with direct trial primality for every $q=2,\ldots,250$ (**249 exact outputs**) and checks **56** composite inputs are rejected by `rank_of_apparition`. Its receipt binds the frozen paper and Python hashes, checker hash and this Lean file.

The Lean theorem covers all admitted **ordinary natural-number inputs** to the modeled arithmetic loop. It does not formalize Python `isinstance`, Boolean rejection, arbitrary integer subclasses, caching or exact exception text. The checked [[PUB02 - Distance helper rank search proof|rank search]], [[PUB02 - Distance bucket and witness proof|bucket/witness]] and [[PUB02 - Optimal distance runner proof|optimal-distance runner]] now use mathematically correct prime factors. An unrestricted Python interpreter refinement remains separate.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Evidence map]]
