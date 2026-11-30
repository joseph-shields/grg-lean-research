import Continuance.ScheduledRecovery.DistanceBucketList

/-!
# Trial division for the supplied prime-factor helper

This source-shaped loop tests 2 and successive odd candidates, repeatedly
removes a found divisor, and stops when the candidate square exceeds the
remainder. For every ordinary integer input q ≥ 2, it returns the ascending
list of distinct prime factors. It is a Lean model of the arithmetic loop;
Python object validation, caching and exception text are separate.
-/

namespace Continuance.ScheduledRecovery

/-- The source inner loop, with a counter for its exact quotient certificate. -/
def stripPower (divisor remainder : ℕ) : ℕ × ℕ :=
  if _h : 0 < remainder ∧ 2 ≤ divisor ∧ remainder % divisor = 0 then
    let answer := stripPower divisor (remainder / divisor)
    (answer.1 + 1, answer.2)
  else (0, remainder)
termination_by remainder
decreasing_by
  exact Nat.div_lt_self _h.1 (by omega)

/-- The strip loop extracts exactly one power and leaves a positive tail not divisible by the candidate. -/
theorem strip_power_spec (divisor remainder : ℕ) (divisor_large : 2 ≤ divisor)
    (positive : 0 < remainder) :
    remainder = divisor ^ (stripPower divisor remainder).1 * (stripPower divisor remainder).2 ∧
      0 < (stripPower divisor remainder).2 ∧
      ¬divisor ∣ (stripPower divisor remainder).2 := by
  induction remainder using Nat.strong_induction_on with
  | h remainder ih =>
      rw [stripPower]
      split_ifs with h
      · have divides : divisor ∣ remainder := Nat.dvd_of_mod_eq_zero h.2.2
        have le : divisor ≤ remainder := Nat.le_of_dvd h.1 divides
        have quotient_pos : 0 < remainder / divisor :=
          Nat.div_pos le (by omega)
        have smaller : remainder / divisor < remainder :=
          Nat.div_lt_self h.1 (by omega)
        obtain ⟨product, tail_pos, tail_not_divides⟩ :=
          ih (remainder / divisor) smaller quotient_pos
        simp only
        constructor
        · calc
            remainder = (remainder / divisor) * divisor :=
              (Nat.div_mul_cancel divides).symm
            _ = (divisor ^ (stripPower divisor (remainder / divisor)).1 *
                (stripPower divisor (remainder / divisor)).2) * divisor :=
              congrArg (· * divisor) product
            _ = divisor ^ ((stripPower divisor (remainder / divisor)).1 + 1) *
                (stripPower divisor (remainder / divisor)).2 := by ring
        · exact ⟨tail_pos, tail_not_divides⟩
      · have not_divides : ¬divisor ∣ remainder := by
          intro divides
          exact h ⟨positive, divisor_large, Nat.mod_eq_zero_of_dvd divides⟩
        simpa using (show remainder = divisor ^ 0 * remainder ∧ 0 < remainder ∧
          ¬divisor ∣ remainder from ⟨by simp, positive, not_divides⟩)


/-- Removing all copies of a prime leaves every other prime divisor unchanged. -/
theorem prime_dvd_strip_power_iff (divisor prime remainder : ℕ)
    (divisor_prime : divisor.Prime) (prime_prime : prime.Prime)
    (different : prime ≠ divisor) (positive : 0 < remainder) :
    prime ∣ (stripPower divisor remainder).2 ↔ prime ∣ remainder := by
  obtain ⟨product, _, _⟩ := strip_power_spec divisor remainder divisor_prime.two_le positive
  have not_divisor : ¬prime ∣ divisor := by
    simpa [Nat.prime_dvd_prime_iff_eq prime_prime divisor_prime] using different
  have not_power : ¬prime ∣ divisor ^ (stripPower divisor remainder).1 := by
    intro divides
    exact not_divisor (prime_prime.dvd_of_dvd_pow divides)
  constructor
  · intro divides
    rw [product]
    exact dvd_mul_of_dvd_right divides _
  · intro divides
    have multiplied : prime ∣ divisor ^ (stripPower divisor remainder).1 *
        (stripPower divisor remainder).2 := product ▸ divides
    exact ((prime_prime.dvd_mul).mp multiplied).resolve_left not_power


/-- The source inner loop removes exactly one distinct prime from the support set. -/
theorem strip_power_prime_factors (divisor remainder : ℕ)
    (divisor_prime : divisor.Prime) (positive : 0 < remainder) :
    (stripPower divisor remainder).2.primeFactors = remainder.primeFactors.erase divisor := by
  classical
  obtain ⟨_, tail_pos, tail_not⟩ :=
    strip_power_spec divisor remainder divisor_prime.two_le positive
  ext prime
  by_cases same : prime = divisor
  · subst prime
    simp [Nat.mem_primeFactors, tail_not]
  · simp only [Finset.mem_erase]
    simp [same, Nat.mem_primeFactors, Nat.ne_of_gt positive, Nat.ne_of_gt tail_pos]
    intro prime_prime
    exact prime_dvd_strip_power_iff divisor prime remainder
      divisor_prime prime_prime same positive


/-- Invariant: no prime factor of the current remainder is below the candidate. -/
def factorsAtLeast (remainder candidate : ℕ) : Prop :=
  ∀ prime, prime.Prime → prime ∣ remainder → candidate ≤ prime

/-- Under the trial invariant, a candidate dividing the remainder is prime. -/
theorem candidate_prime_of_divides (remainder candidate : ℕ)
    (candidate_large : 2 ≤ candidate)
    (lower : factorsAtLeast remainder candidate) (divides : candidate ∣ remainder) :
    candidate.Prime := by
  obtain ⟨prime, prime_prime, prime_divides⟩ :=
    Nat.exists_prime_and_dvd (by omega : candidate ≠ 1)
  have prime_le : prime ≤ candidate := Nat.le_of_dvd (by omega) prime_divides
  have candidate_le : candidate ≤ prime := lower prime prime_prime (prime_divides.trans divides)
  have equals : prime = candidate := le_antisymm prime_le candidate_le
  rwa [equals] at prime_prime

/-- If the candidate has passed the square-root bound, a positive tail is prime or one. -/
theorem tail_prime_or_one (remainder candidate : ℕ)
    (positive : 0 < remainder) (large : remainder < candidate * candidate)
    (lower : factorsAtLeast remainder candidate) :
    remainder = 1 ∨ remainder.Prime := by
  by_cases one : remainder = 1
  · exact Or.inl one
  · right
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro divisor divisor_large divisor_small divides
    have sqrt_small : remainder.sqrt < candidate := Nat.sqrt_lt.mpr large
    obtain ⟨prime, prime_prime, prime_divides⟩ :=
      Nat.exists_prime_and_dvd (by omega : divisor ≠ 1)
    have prime_le : prime ≤ divisor := Nat.le_of_dvd (by omega) prime_divides
    have prime_lt : prime < candidate := lt_of_le_of_lt (prime_le.trans divisor_small) sqrt_small
    exact (not_lt_of_ge (lower prime prime_prime (prime_divides.trans divides))) prime_lt

/-- The exact source candidate progression, two then successive odd numbers. -/
def nextTrialCandidate (candidate : ℕ) : ℕ :=
  if candidate = 2 then 3 else candidate + 2

/-- The source skips only even candidates, which cannot be prime after two. -/
theorem prime_ge_next_candidate (candidate prime : ℕ)
    (candidate_shape : candidate = 2 ∨ Odd candidate) (candidate_large : 2 ≤ candidate)
    (prime_prime : prime.Prime) (later : candidate < prime) :
    nextTrialCandidate candidate ≤ prime := by
  rcases candidate_shape with rfl | ⟨offset, shape⟩
  · simp [nextTrialCandidate]
    omega
  · have candidate_ne_two : candidate ≠ 2 := by omega
    have prime_ne_two : prime ≠ 2 := by omega
    obtain ⟨prime_offset, prime_shape⟩ := prime_prime.odd_of_ne_two prime_ne_two
    simp [nextTrialCandidate, candidate_ne_two]
    omega


/-- The loop keeps testing two or odd candidates, all at least two. -/
theorem next_trial_candidate_shape (candidate : ℕ)
    (shape : candidate = 2 ∨ Odd candidate) (large : 2 ≤ candidate) :
    nextTrialCandidate candidate = 2 ∨ Odd (nextTrialCandidate candidate) := by
  rcases shape with rfl | ⟨offset, equals⟩
  · right
    exact ⟨1, by simp [nextTrialCandidate]⟩
  · have not_two : candidate ≠ 2 := by omega
    right
    refine ⟨offset + 1, ?_⟩
    simp [nextTrialCandidate, not_two]
    omega

/-- Skipping a nondividing candidate preserves the lower-prime invariant. -/
theorem factors_at_least_next_of_no_divides (remainder candidate : ℕ)
    (shape : candidate = 2 ∨ Odd candidate) (large : 2 ≤ candidate)
    (lower : factorsAtLeast remainder candidate)
    (not_divides : ¬candidate ∣ remainder) :
    factorsAtLeast remainder (nextTrialCandidate candidate) := by
  intro prime prime_prime divides
  have old_bound := lower prime prime_prime divides
  have later : candidate < prime := by
    have different : prime ≠ candidate := by
      intro equal
      exact not_divides (equal ▸ divides)
    omega
  exact prime_ge_next_candidate candidate prime shape large prime_prime later

/-- Dividing out a found prime preserves the invariant at the next candidate. -/
theorem factors_at_least_next_after_strip (remainder candidate : ℕ)
    (positive : 0 < remainder) (shape : candidate = 2 ∨ Odd candidate)
    (large : 2 ≤ candidate) (candidate_prime : candidate.Prime)
    (lower : factorsAtLeast remainder candidate) :
    factorsAtLeast (stripPower candidate remainder).2 (nextTrialCandidate candidate) := by
  intro prime prime_prime divides_tail
  obtain ⟨_, _, not_candidate⟩ :=
    strip_power_spec candidate remainder large positive
  have different : prime ≠ candidate := by
    intro equal
    exact not_candidate (equal ▸ divides_tail)
  have divides_original := (prime_dvd_strip_power_iff candidate prime remainder
    candidate_prime prime_prime different positive).mp divides_tail
  have later : candidate < prime := by
    have old_bound := lower prime prime_prime divides_original
    omega
  exact prime_ge_next_candidate candidate prime shape large prime_prime later


/-- Finding a divisor strictly decreases the remaining integer. -/
theorem strip_power_tail_lt (remainder candidate : ℕ)
    (positive : 0 < remainder) (large : 2 ≤ candidate)
    (divides : candidate ∣ remainder) :
    (stripPower candidate remainder).2 < remainder := by
  have candidate_le : candidate ≤ remainder := Nat.le_of_dvd positive divides
  have quotient_pos : 0 < remainder / candidate := Nat.div_pos candidate_le (by omega)
  have quotient_lt : remainder / candidate < remainder :=
    Nat.div_lt_self positive (by omega)
  have spec := strip_power_spec candidate (remainder / candidate) large quotient_pos
  have tail_divides : (stripPower candidate (remainder / candidate)).2 ∣
      remainder / candidate := by
    refine ⟨candidate ^ (stripPower candidate (remainder / candidate)).1, ?_⟩
    calc
      remainder / candidate = candidate ^ (stripPower candidate (remainder / candidate)).1 *
        (stripPower candidate (remainder / candidate)).2 := spec.1
      _ = (stripPower candidate (remainder / candidate)).2 *
        candidate ^ (stripPower candidate (remainder / candidate)).1 := Nat.mul_comm _ _
  have tail_le : (stripPower candidate (remainder / candidate)).2 ≤
      remainder / candidate := Nat.le_of_dvd quotient_pos tail_divides
  have h : 0 < remainder ∧ 2 ≤ candidate ∧ remainder % candidate = 0 :=
    ⟨positive, large, Nat.mod_eq_zero_of_dvd divides⟩
  rw [stripPower.eq_1, dite_eq_left h]
  exact tail_le.trans_lt quotient_lt

/-- The source's candidate sequence stays in the admitted integer domain. -/
theorem next_trial_candidate_large (candidate : ℕ) (large : 2 ≤ candidate) :
    2 ≤ nextTrialCandidate candidate := by
  unfold nextTrialCandidate
  split_ifs <;> omega


/-- Source-shaped outer loop: test two and odd candidates until the square bound fails. -/
def trialPrimeFactors (remainder candidate : ℕ)
    (positive : 0 < remainder) (large : 2 ≤ candidate) : List ℕ :=
  if _bound : candidate * candidate ≤ remainder then
    if _divisible : remainder % candidate = 0 then
      let tail := (stripPower candidate remainder).2
      candidate :: trialPrimeFactors tail (nextTrialCandidate candidate)
        (strip_power_spec candidate remainder large positive).2.1
        (next_trial_candidate_large candidate large)
    else
      trialPrimeFactors remainder (nextTrialCandidate candidate)
        positive (next_trial_candidate_large candidate large)
  else if remainder > 1 then [remainder] else []
termination_by 2 * remainder - candidate
decreasing_by
  all_goals
    have candidate_le : candidate ≤ remainder := by nlinarith
    have next_gt : candidate < nextTrialCandidate candidate := by
      unfold nextTrialCandidate
      split_ifs <;> omega
    first
    | have tail_lt := strip_power_tail_lt remainder candidate positive large
        (Nat.dvd_of_mod_eq_zero _divisible)
      omega
    | omega


/-- The outer source loop emits exactly the prime-factor support. -/
theorem trial_prime_factors_support (remainder candidate : ℕ)
    (positive : 0 < remainder) (large : 2 ≤ candidate)
    (shape : candidate = 2 ∨ Odd candidate)
    (lower : factorsAtLeast remainder candidate) :
    (trialPrimeFactors remainder candidate positive large).toFinset = remainder.primeFactors := by
  fun_induction trialPrimeFactors remainder candidate positive large with
  | case1 q d hp hd bound divisible tail ih =>
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero divisible
      have dprime : d.Prime := candidate_prime_of_divides q d hd lower hdvd
      have tail_support := ih (next_trial_candidate_shape d shape hd)
        (factors_at_least_next_after_strip q d hp shape hd dprime lower)
      rw [List.toFinset_cons, tail_support, strip_power_prime_factors d q dprime hp]
      have member : d ∈ q.primeFactors := Nat.mem_primeFactors.mpr
        ⟨dprime, hdvd, Nat.ne_of_gt hp⟩
      exact Finset.insert_erase member
  | case2 q d hp hd bound not_divides ih =>
      exact ih (next_trial_candidate_shape d shape hd)
        (factors_at_least_next_of_no_divides q d shape hd lower
          (fun dvd => not_divides (Nat.mod_eq_zero_of_dvd dvd)))
  | case3 q d hp hd not_bound bigger =>
      have prime : q.Prime :=
        (tail_prime_or_one q d hp (by omega) lower).resolve_left (by omega)
      simp [prime.primeFactors]
  | case4 q d hp hd not_bound not_bigger =>
      have one : q = 1 := by omega
      simp [one]



/-- The emitted distinct factors appear in the source's increasing order. -/
theorem trial_prime_factors_sorted (remainder candidate : ℕ)
    (positive : 0 < remainder) (large : 2 ≤ candidate)
    (shape : candidate = 2 ∨ Odd candidate)
    (lower : factorsAtLeast remainder candidate) :
    (trialPrimeFactors remainder candidate positive large).Pairwise (· < ·) := by
  fun_induction trialPrimeFactors remainder candidate positive large with
  | case1 q d hp hd bound divisible tail ih =>
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero divisible
      have dprime : d.Prime := candidate_prime_of_divides q d hd lower hdvd
      have next_shape := next_trial_candidate_shape d shape hd
      have next_lower := factors_at_least_next_after_strip q d hp shape hd dprime lower
      have tail_sorted := ih next_shape next_lower
      apply List.Pairwise.cons
      · intro other member
        have support := trial_prime_factors_support tail (nextTrialCandidate d)
          (strip_power_spec d q hd hp).2.1 (next_trial_candidate_large d hd)
          next_shape next_lower
        have in_factors : other ∈ tail.primeFactors := by
          rw [← support]
          exact List.mem_toFinset.mpr member
        have other_prime := (Nat.mem_primeFactors.mp in_factors).1
        have other_divides := (Nat.mem_primeFactors.mp in_factors).2.1
        have next_le := next_lower other other_prime other_divides
        have d_lt_next : d < nextTrialCandidate d := by
          unfold nextTrialCandidate
          split_ifs <;> omega
        exact d_lt_next.trans_le next_le
      · exact tail_sorted
  | case2 q d hp hd bound not_divides ih =>
      exact ih (next_trial_candidate_shape d shape hd)
        (factors_at_least_next_of_no_divides q d shape hd lower
          (fun dvd => not_divides (Nat.mod_eq_zero_of_dvd dvd)))
  | case3 q d hp hd not_bound bigger =>
      simp
  | case4 q d hp hd not_bound not_bigger =>
      simp


/-- On every admitted source input, the returned list is exactly the ordered prime support. -/
theorem trial_prime_factors_exact (modulus : ℕ) (admitted : 2 ≤ modulus) :
    trialPrimeFactors modulus 2 (by omega) (by omega) = modulus.primeFactors.sort := by
  have lower : factorsAtLeast modulus 2 := by
    intro prime prime_prime _
    exact prime_prime.two_le
  have support := trial_prime_factors_support modulus 2 (by omega) (by omega)
    (Or.inl rfl) lower
  have increasing := trial_prime_factors_sorted modulus 2 (by omega) (by omega)
    (Or.inl rfl) lower
  have weak : (trialPrimeFactors modulus 2 (by omega) (by omega)).Pairwise (· ≤ ·) :=
    increasing.imp (fun h => Nat.le_of_lt h)
  have sorted := (List.toFinset_sort (r := (· ≤ ·)) increasing.nodup).mpr weak
  rw [support] at sorted
  exact sorted.symm


/-- The rank routine's singleton factor test is exact on its admitted integer inputs. -/
theorem trial_prime_input_iff (modulus : ℕ) (admitted : 2 ≤ modulus) :
    trialPrimeFactors modulus 2 (by omega) (by omega) = [modulus] ↔ modulus.Prime := by
  have lower : factorsAtLeast modulus 2 := by
    intro prime prime_prime _
    exact prime_prime.two_le
  constructor
  · intro singleton
    have support := trial_prime_factors_support modulus 2 (by omega) (by omega)
      (Or.inl rfl) lower
    have member : modulus ∈ modulus.primeFactors := by
      rw [← support, singleton]
      simp
    exact (Nat.mem_primeFactors.mp member).1
  · intro prime
    rw [trial_prime_factors_exact modulus admitted, prime.primeFactors]
    simp

end Continuance.ScheduledRecovery
